import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { mkdir, readFile, writeFile } from 'node:fs/promises';
import { join } from 'node:path';
import { getCreateAccountInstruction, getTransferSolInstruction } from '@solana-program/system';
import {
  address, appendTransactionMessageInstructions, compileTransaction, createNoopSigner, createTransactionMessage, generateKeyPairSigner,
  getBase64EncodedWireTransaction, getSignatureFromTransaction, getTransactionDecoder, lamports, pipe,
  setTransactionMessageFeePayerSigner, signTransactionMessageWithSigners,
} from '@solana/kit';
import { FailedTransactionMetadata, LiteSVM } from 'litesvm';
import { publishReceiptInstruction, RECEIPT_ACCOUNT_SIZE, verifyReceiptAnchor } from './client.mjs';
import { readTraceRuleBinary, runTraceRule } from './trace-rule.mjs';

const FORMAT = 'foundra-trace/canary/v1';
const MEMO = address('MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr');
const USE_CASE = { pot: '400000', winningStake: '120000', start: '0', stop: '120000' };
const ACTORS = ['feePayer', 'publisher', 'vault', 'recipient', 'planReceipt', 'evidenceReceipt'];

function digest(bytes) {
  return createHash('sha256').update(bytes).digest('hex');
}

function encode(value) {
  return Buffer.from(JSON.stringify(value));
}

function readBinaries() {
  const anchor = readFileSync(new URL('./build/receipt-anchor.so', import.meta.url));
  return { anchor, anchorSha256: digest(anchor), ruleSha256: digest(readTraceRuleBinary()) };
}

function parseAmount(value) {
  if (typeof value !== 'string' || !/^(0|[1-9][0-9]{0,6})$/.test(value) || BigInt(value) > 1_000_000n) {
    throw new Error('Expected a canary amount from 0 to 1,000,000 lamports.');
  }
  return BigInt(value);
}

function initializeVm(plan, binaries) {
  assert.equal(plan.format, FORMAT);
  assert.equal(plan.anchorSha256, binaries.anchorSha256, 'Receipt Anchor binary hash differs.');
  assert.equal(plan.ruleSha256, binaries.ruleSha256, 'Trace rule binary hash differs.');
  assert.deepEqual(plan.rule, USE_CASE, 'Unexpected payout rule inputs for this canary.');
  const svm = new LiteSVM();
  const keys = [plan.anchorProgram, ...ACTORS.map(role => plan.accounts[role])].map(address);
  assert.equal(new Set(keys).size, keys.length, 'Canary account roles must use distinct keys.');
  for (const key of keys) assert.equal(svm.getAccount(key).exists, false, 'Canary key overlaps a built-in account.');
  svm.addProgram(plan.anchorProgram, binaries.anchor);
  for (const role of ['feePayer', 'vault', 'recipient']) {
    const funded = svm.airdrop(plan.accounts[role], lamports(20_000_000n));
    assert.ok(funded && !(funded instanceof FailedTransactionMetadata), 'Unable to initialize canary funds.');
  }
  return svm;
}

function receiptInstructions(svm, program, payer, publisher, receipt, bytes) {
  const space = BigInt(RECEIPT_ACCOUNT_SIZE);
  return [getCreateAccountInstruction({ payer, newAccount: receipt, space, programAddress: program,
    lamports: svm.minimumBalanceForRentExemption(space) }), publishReceiptInstruction(program, receipt, publisher, bytes)];
}

function transferInstructions(vault, recipient, amount, traceId) {
  return [getTransferSolInstruction({ source: vault, destination: recipient, amount }),
    { programAddress: MEMO, accounts: [], data: Buffer.from(`foundra-trace/v1/${traceId}`) }];
}

function decodeWire(wire) {
  assert.ok(typeof wire === 'string' && wire.length <= 1644, 'Invalid Solana wire transaction length.');
  const bytes = Buffer.from(wire, 'base64');
  assert.ok(bytes.length <= 1232 && bytes.toString('base64') === wire, 'Invalid transaction encoding.');
  return getTransactionDecoder().decode(bytes);
}

async function executeStage(svm, name, payer, instructions, replay) {
  const slot = svm.getClock().slot + 1n;
  svm.warpToSlot(slot);
  svm.expireBlockhash();
  const message = pipe(createTransactionMessage({ version: 0 }),
    value => setTransactionMessageFeePayerSigner(payer, value),
    value => svm.setTransactionMessageLifetimeUsingLatestBlockhash(value),
    value => appendTransactionMessageInstructions(instructions, value));
  const transaction = replay ? decodeWire(replay.wire) : await signTransactionMessageWithSigners(message);
  if (replay) {
    const expected = compileTransaction(message);
    assert.ok(Buffer.from(transaction.messageBytes).equals(expected.messageBytes), `${name} message does not match the committed instructions.`);
    assert.equal(replay.slot, slot.toString(), `${name} slot does not match the replay.`);
    assert.equal(replay.signature, getSignatureFromTransaction(transaction), `${name} signature reference does not match the wire bytes.`);
  }
  const result = svm.sendTransaction(transaction);
  assert.ok(!(result instanceof FailedTransactionMetadata), `${name} transaction was rejected: ${result}`);
  return { slot: slot.toString(), signature: getSignatureFromTransaction(transaction),
    wire: getBase64EncodedWireTransaction(transaction) };
}

function verifySealed(svm, plan, receipt, bytes) {
  assert.ok(verifyReceiptAnchor(svm.getAccount(receipt), plan.anchorProgram, plan.accounts.publisher, bytes),
    'Receipt account does not match the publisher and committed bytes.');
}

async function run(plan, amount, actors, binaries, replay) {
  const svm = initializeVm(plan, binaries);
  const { feePayer, publisher, vault, recipient, planReceipt, evidenceReceipt } = actors;
  const planBytes = encode(plan);
  const traceId = digest(planBytes);
  const commit = await executeStage(svm, 'Rule receipt', feePayer,
    receiptInstructions(svm, plan.anchorProgram, feePayer, publisher, planReceipt, planBytes), replay?.transactions.commit);
  verifySealed(svm, plan, planReceipt.address, planBytes);

  const vaultBefore = svm.getBalance(vault.address);
  const recipientBefore = svm.getBalance(recipient.address);
  const transfer = await executeStage(svm, 'Traced transfer', feePayer,
    transferInstructions(vault, recipient.address, amount, traceId), replay?.transactions.transfer);

  const sample = { ...Object.fromEntries(Object.entries(plan.rule).map(([key, value]) => [key, BigInt(value)])),
    vaultBefore, recipientBefore, vaultAfter: svm.getBalance(vault.address), recipientAfter: svm.getBalance(recipient.address) };
  const { programSha256, results: [evaluation] } = await runTraceRule([sample]);
  assert.equal(programSha256, plan.ruleSha256, 'Trace rule changed between commitment and execution.');
  const evidence = { traceId, planSignature: commit.signature, transferSignature: transfer.signature,
    transferSlot: transfer.slot, amount: amount.toString(), evaluation };
  if (replay) assert.deepEqual(replay.evidence, evidence, 'Claimed evidence differs from the executed transfer and Lean result.');

  const evidenceBytes = encode(evidence);
  const seal = await executeStage(svm, 'Evidence receipt', feePayer,
    receiptInstructions(svm, plan.anchorProgram, feePayer, publisher, evidenceReceipt, evidenceBytes), replay?.transactions.seal);
  verifySealed(svm, plan, planReceipt.address, planBytes);
  verifySealed(svm, plan, evidenceReceipt.address, evidenceBytes);
  return { format: FORMAT, environment: 'litesvm', plan, evidence,
    evidenceSha256: digest(evidenceBytes), transactions: { commit, transfer, seal } };
}

export async function createTraceCanary(amount) {
  const keys = await Promise.all(Array.from({ length: ACTORS.length + 1 }, () => generateKeyPairSigner()));
  const actors = Object.fromEntries(ACTORS.map((role, index) => [role, keys[index]]));
  const binaries = readBinaries();
  const plan = { format: FORMAT, anchorProgram: keys.at(-1).address, anchorSha256: binaries.anchorSha256,
    ruleSha256: binaries.ruleSha256, accounts: Object.fromEntries(ACTORS.map(role => [role, actors[role].address])),
    rule: USE_CASE };
  return run(plan, parseAmount(amount), actors, binaries);
}

export async function verifyTraceCanary(bundle) {
  assert.equal(bundle.format, FORMAT);
  assert.equal(bundle.environment, 'litesvm');
  assert.ok(bundle.transactions?.commit && bundle.transactions?.transfer && bundle.transactions?.seal,
    'All three signed transactions are required.');
  const actors = Object.fromEntries(ACTORS.map(role => [role, createNoopSigner(address(bundle.plan.accounts[role]))]));
  const replay = await run(bundle.plan, parseAmount(bundle.evidence.amount), actors, readBinaries(), bundle);
  assert.equal(replay.evidenceSha256, bundle.evidenceSha256, 'Evidence digest differs from the replay.');
  return { verified: true, environment: replay.environment, traceId: replay.evidence.traceId,
    expectedLamports: replay.evidence.evaluation.expectedLamports, observedLamports: replay.evidence.evaluation.recipientCreditLamports,
    rulePassed: replay.evidence.evaluation.passed, evidenceSha256: replay.evidenceSha256 };
}

if (import.meta.main) {
  const [mode, path] = process.argv.slice(2);
  if (mode === 'run' && path) {
    await mkdir(path, { recursive: true });
    for (const [name, amount] of [['exact-payout', '400000'], ['one-lamport-short', '399999']]) {
      const bundle = await createTraceCanary(amount);
      const result = await verifyTraceCanary(bundle);
      const file = join(path, `${name}.json`);
      await writeFile(file, JSON.stringify(bundle, null, 2) + '\n');
      console.log(JSON.stringify({ file, ...result }));
    }
  } else if (mode === 'verify' && path) {
    console.log(JSON.stringify(await verifyTraceCanary(JSON.parse(await readFile(path, 'utf8'))), null, 2));
  } else {
    throw new Error('Use run <output-directory> or verify <bundle.json>.');
  }
}
