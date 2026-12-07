import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { generateKeyPairSync, sign } from 'node:crypto';
import { mkdtemp, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { getTransferSolInstruction } from '@solana-program/system';
import {
  appendTransactionMessageInstructions,
  createSolanaRpcFromTransport,
  createTransactionMessage,
  generateKeyPairSigner,
  getBase58Decoder,
  getBase64EncodedWireTransaction,
  getCompiledTransactionMessageDecoder,
  getSignatureFromTransaction,
  lamports,
  setTransactionMessageFeePayerSigner,
  signTransactionMessageWithSigners,
} from '@solana/kit';
import { FailedTransactionMetadata, LiteSVM } from 'litesvm';
import { collectSettlement, MEMO_PROGRAM, PLAN_FORMAT, payoutMemo, planDigest, planSigningBytes } from './settlement-evidence.mjs';

const verifier = fileURLToPath(new URL('./.lake/build/bin/verify-settlement', import.meta.url));
const pot = 10_000_003n;
const weight = 7n;
const reserve = 5_000_000n;
const startingVault = pot + reserve;
const genesisHash = '11111111111111111111111111111111';
const base58Decoder = getBase58Decoder();
const messageDecoder = getCompiledTransactionMessageDecoder();

function readBalance(vm, account) {
  const balance = vm.getBalance(account.address);
  assert.equal(typeof balance, 'bigint');
  return balance;
}

async function observeTransfers(reduceFinalPayment, useWrongMemo = false) {
  const vm = new LiteSVM().withSigverify(true);
  const [vault, payer, ...recipients] = await Promise.all(
    Array.from({ length: 5 }, () => generateKeyPairSigner()),
  );
  for (const account of [vault, payer, ...recipients]) {
    const funding = account === vault ? startingVault : 5_000_000n;
    assert.ok(!(vm.airdrop(account.address, lamports(funding)) instanceof FailedTransactionMetadata));
    assert.equal(readBalance(vm, account), funding);
  }

  const claims = [];
  const boundaries = [0n, 1n, 3n, 7n];
  const payouts = [1_428_571n, 2_857_144n, 5_714_288n];
  const { publicKey, privateKey } = generateKeyPairSync('ed25519');
  const publisher = base58Decoder.decode(publicKey.export({ type: 'spki', format: 'der' }).subarray(-32));
  const expected = { publisher, termsHash: '11'.repeat(32), resolutionHash: '22'.repeat(32) };
  const plan = Buffer.from(JSON.stringify({
    format: PLAN_FORMAT, genesisHash, vault: vault.address,
    termsHash: expected.termsHash, resolutionHash: expected.resolutionHash,
    pot: pot.toString(), totalWeight: weight.toString(), initialVault: startingVault.toString(),
    claims: recipients.map((recipient, index) => ({ recipient: recipient.address, stop: boundaries[index + 1].toString() })),
  }));
  const digest = planDigest(plan);
  const evidence = { plan: plan.toString('base64'),
    planSignature: base58Decoder.decode(sign(null, planSigningBytes(plan), privateKey)), transactions: [] };
  const records = new Map();
  for (const [index, recipient] of recipients.entries()) {
    const vaultBefore = readBalance(vm, vault);
    const recipientBefore = readBalance(vm, recipient);
    const amount = payouts[index] - (reduceFinalPayment && index === recipients.length - 1 ? 1n : 0n);
    let message = createTransactionMessage({ version: 0 });
    message = setTransactionMessageFeePayerSigner(payer, message);
    message = vm.setTransactionMessageLifetimeUsingLatestBlockhash(message);
    message = appendTransactionMessageInstructions(
      [getTransferSolInstruction({ source: vault, destination: recipient.address, amount }),
        { programAddress: MEMO_PROGRAM, accounts: [], data: payoutMemo(digest, useWrongMemo ? index + 1 : index) }],
      message,
    );
    const signed = await signTransactionMessageWithSigners(message);
    const id = getSignatureFromTransaction(signed);
    const accounts = messageDecoder.decode(signed.messageBytes).staticAccounts;
    const preBalances = accounts.map(account => vm.getBalance(account) ?? 0n);
    const result = vm.sendTransaction(signed);
    assert.ok(!(result instanceof FailedTransactionMetadata), `Signed transfer failed: ${result}`);
    const postBalances = accounts.map(account => vm.getBalance(account) ?? 0n);
    evidence.transactions.push(id);
    records.set(id, { slot: vm.getClock().slot, version: 0,
      transaction: [getBase64EncodedWireTransaction(signed), 'base64'],
      meta: { err: null, preBalances, postBalances },
    });
    claims.push({
      start: boundaries[index].toString(),
      stop: boundaries[index + 1].toString(),
      vaultBefore,
      vaultAfter: readBalance(vm, vault),
      recipientBefore,
      recipientAfter: readBalance(vm, recipient),
    });
  }
  return { evidence, expected, records, manifest: {
    pot: pot.toString(), totalWeight: weight.toString(), initialVault: startingVault.toString(), claims,
  } };
}

function rpcFor(records, genesis = genesisHash) {
  return createSolanaRpcFromTransport(async ({ payload }) => {
    const { method, params, id } = payload;
    if (method === 'getGenesisHash') return { jsonrpc: '2.0', id, result: genesis };
    assert.equal(method, 'getTransaction');
    // Kit omits explicit finalized because it is the RPC server default.
    assert.deepEqual({ commitment: 'finalized', ...params[1] },
      { commitment: 'finalized', encoding: 'base64', maxSupportedTransactionVersion: 0 });
    return { jsonrpc: '2.0', id, result: records.get(params[0]) ?? null };
  });
}

// Keep all u64 values exact when they cross the JavaScript JSON boundary.
async function verify(directory, name, settlement) {
  const manifest = join(directory, `${name}.json`);
  await writeFile(manifest, JSON.stringify(settlement, (_, value) =>
    typeof value === 'bigint' ? value.toString() : value));
  const result = spawnSync(verifier, [manifest], { encoding: 'utf8' });
  if (result.error) throw result.error;
  assert.ok([0, 1].includes(result.status), result.stderr);
  const summary = JSON.parse(result.stdout);
  assert.equal(result.status, summary.accepted ? 0 : 1);
  return summary;
}

test('Lean verifies a complete signed batch and rejects a signed one-lamport shortfall', async (t) => {
  const directory = await mkdtemp(join(tmpdir(), 'foundra-settlement-'));
  t.after(() => rm(directory, { recursive: true, force: true }));
  const exactBatch = await observeTransfers(false);
  const shortBatch = await observeTransfers(true);
  const { manifest: exact } = await collectSettlement(exactBatch.evidence, exactBatch.expected, rpcFor(exactBatch.records));
  const { manifest: short } = await collectSettlement(shortBatch.evidence, shortBatch.expected, rpcFor(shortBatch.records));
  assert.deepEqual(exact, exactBatch.manifest);
  const exactResult = await verify(directory, 'complete', exact);
  const shortResult = await verify(directory, 'short', short);
  assert.equal(exactResult.accepted, true);
  assert.equal(BigInt(exactResult.endingVaultLamports), reserve);
  assert.equal(shortResult.accepted, false);
  assert.equal(BigInt(shortResult.endingVaultLamports), reserve + 1n);
  t.diagnostic(`Settled ${pot} lamports across ${exact.claims.length} signed transfers. The signed short batch failed the check.`);

  assert.equal((await verify(directory, 'missing', { ...exact, claims: exact.claims.slice(0, 2) })).accepted, false);
  const overlapping = structuredClone(exact);
  overlapping.claims[1].start = 0n;
  assert.equal((await verify(directory, 'overlap', overlapping)).accepted, false);
  const disconnected = structuredClone(exact);
  disconnected.claims[1].vaultBefore += 1n;
  disconnected.claims[1].vaultAfter += 1n;
  assert.equal((await verify(directory, 'broken-vault-chain', disconnected)).accepted, false);
});

test('the reader rejects revised terms, substituted payouts, and inconsistent finalized metadata', async () => {
  const { evidence, expected, records } = await observeTransfers(false);
  const noRpc = createSolanaRpcFromTransport(async () => assert.fail('Rejected input must make no RPC calls.'));
  await assert.rejects(collectSettlement(evidence, { ...expected, termsHash: 'ab'.repeat(32) }, noRpc), /agreed market terms/);
  await assert.rejects(collectSettlement(evidence, { ...expected, resolutionHash: 'cd'.repeat(32) }, noRpc), /accepted resolution/);
  const revised = JSON.parse(Buffer.from(evidence.plan, 'base64').toString('utf8'));
  revised.pot = '10000004';
  await assert.rejects(collectSettlement({ ...evidence, plan: Buffer.from(JSON.stringify(revised)).toString('base64') },
    expected, noRpc), /Plan signature/);
  await assert.rejects(collectSettlement(evidence, expected, rpcFor(records, '22222222222222222222222222222222')), /genesis hash/);
  const [first, second, third] = evidence.transactions;
  await assert.rejects(collectSettlement({ ...evidence, transactions: [first, first, third] }, expected, noRpc), /distinct/);
  await assert.rejects(collectSettlement(evidence, expected, rpcFor(new Map())), /unavailable/);

  const changedBalance = structuredClone(records);
  const firstRecord = changedBalance.get(first);
  // The signed transaction has the fee payer first and the vault as its other signer.
  firstRecord.meta.postBalances[1] += 1n;
  await assert.rejects(collectSettlement(evidence, expected, rpcFor(changedBalance)), /Balance changes/);
  const alteredWire = structuredClone(records);
  const modified = Buffer.from(alteredWire.get(first).transaction[0], 'base64');
  modified[65] ^= 1; // Change the vault signature while preserving the transaction ID.
  alteredWire.get(first).transaction[0] = modified.toString('base64');
  await assert.rejects(collectSettlement(evidence, expected, rpcFor(alteredWire)), /Invalid wire transaction signature/);

  const replacement = await observeTransfers(false);
  await assert.rejects(collectSettlement({ ...evidence, transactions: [replacement.evidence.transactions[0], second, third] },
    expected, rpcFor(new Map([...records, ...replacement.records]))), /vault must sign/);
  const wrongMemo = await observeTransfers(false, true);
  await assert.rejects(collectSettlement(wrongMemo.evidence, wrongMemo.expected, rpcFor(wrongMemo.records)), /memo does not commit/);
});

test('the verifier accepts full-range u64 values and a 10,000-claim batch', async (t) => {
  const directory = await mkdtemp(join(tmpdir(), 'foundra-settlement-'));
  t.after(() => rm(directory, { recursive: true, force: true }));
  const max = (1n << 64n) - 1n;
  const fullRange = {
    pot: max, totalWeight: max, initialVault: max,
    claims: [{ start: 0n, stop: max, vaultBefore: max, vaultAfter: 0n,
      recipientBefore: 0n, recipientAfter: max }],
  };
  assert.equal((await verify(directory, 'max-u64', fullRange)).accepted, true);

  const count = 10_000;
  const claims = Array.from({ length: count }, (_, index) => {
    const start = BigInt(index);
    const vaultBefore = BigInt(count) - start;
    return { start, stop: start + 1n, vaultBefore, vaultAfter: vaultBefore - 1n,
      recipientBefore: 0n, recipientAfter: 1n };
  });
  const large = await verify(directory, 'large', {
    pot: BigInt(count), totalWeight: BigInt(count), initialVault: BigInt(count), claims,
  });
  assert.equal(large.accepted, true);
  assert.equal(large.claims, count);
  assert.equal(BigInt(large.endingVaultLamports), 0n);
  t.diagnostic(`Checked a synthetic manifest with ${count.toLocaleString('en-US')} claims.`);
});
