import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdtemp, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { getTransferSolInstruction } from '@solana-program/system';
import {
  appendTransactionMessageInstructions,
  createTransactionMessage,
  generateKeyPairSigner,
  lamports,
  setTransactionMessageFeePayerSigner,
  signTransactionMessageWithSigners,
} from '@solana/kit';
import { FailedTransactionMetadata, LiteSVM } from 'litesvm';

const verifier = fileURLToPath(new URL('./.lake/build/bin/verify-settlement', import.meta.url));
const pot = 10_000_003n;
const weight = 7n;
const reserve = 5_000_000n;
const startingVault = pot + reserve;

function readBalance(vm, account) {
  const balance = vm.getBalance(account.address);
  assert.equal(typeof balance, 'bigint');
  return balance;
}

async function observeTransfers(reduceFinalPayment) {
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
  for (const [index, recipient] of recipients.entries()) {
    const vaultBefore = readBalance(vm, vault);
    const recipientBefore = readBalance(vm, recipient);
    const amount = payouts[index] - (reduceFinalPayment && index === recipients.length - 1 ? 1n : 0n);
    let message = createTransactionMessage({ version: 0 });
    message = setTransactionMessageFeePayerSigner(payer, message);
    message = vm.setTransactionMessageLifetimeUsingLatestBlockhash(message);
    message = appendTransactionMessageInstructions(
      [getTransferSolInstruction({ source: vault, destination: recipient.address, amount })],
      message,
    );
    const signed = await signTransactionMessageWithSigners(message);
    const result = vm.sendTransaction(signed);
    assert.ok(!(result instanceof FailedTransactionMetadata), `Signed transfer failed: ${result}`);
    claims.push({
      start: boundaries[index],
      stop: boundaries[index + 1],
      vaultBefore,
      vaultAfter: readBalance(vm, vault),
      recipientBefore,
      recipientAfter: readBalance(vm, recipient),
    });
  }
  return { pot, totalWeight: weight, initialVault: startingVault, claims };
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
  const exact = await observeTransfers(false);
  const short = await observeTransfers(true);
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
