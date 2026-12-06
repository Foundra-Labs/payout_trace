import assert from 'node:assert/strict';
import { createTraceCanary, verifyTraceCanary } from './trace-canary.mjs';

const exact = await createTraceCanary('400000');
const short = await createTraceCanary('399999');
const matched = await verifyTraceCanary(exact);
const mismatch = await verifyTraceCanary(short);
assert.equal(matched.rulePassed, true);
assert.equal(mismatch.rulePassed, false);
assert.equal(mismatch.expectedLamports, '400000');
assert.equal(mismatch.observedLamports, '399999');
assert.notEqual(matched.traceId, mismatch.traceId);
assert.equal(short.evidence.evaluation.vaultMatches, false);
assert.equal(short.evidence.evaluation.recipientMatches, false);
assert.ok(BigInt(exact.transactions.commit.slot) < BigInt(exact.transactions.transfer.slot));
assert.ok(BigInt(exact.transactions.transfer.slot) < BigInt(exact.transactions.seal.slot));

const alteredResult = structuredClone(short);
alteredResult.evidence.evaluation.passed = true;
await assert.rejects(verifyTraceCanary(alteredResult), /claimed evidence differs/i);

const alteredAmount = structuredClone(short);
alteredAmount.evidence.amount = '400000';
await assert.rejects(verifyTraceCanary(alteredAmount), /traced transfer message/i);

const swappedTransfer = structuredClone(exact);
swappedTransfer.transactions.transfer = short.transactions.transfer;
await assert.rejects(verifyTraceCanary(swappedTransfer), /traced transfer message/i);

const forgedSignature = structuredClone(exact);
const wire = Buffer.from(forgedSignature.transactions.transfer.wire, 'base64');
assert.equal(wire[0], 2, 'Transfer should have a fee payer and vault signer.');
wire[1 + 64] ^= 1;
forgedSignature.transactions.transfer.wire = wire.toString('base64');
await assert.rejects(verifyTraceCanary(forgedSignature), /traced transfer transaction was rejected/i);

const reordered = structuredClone(exact);
reordered.transactions.transfer.slot = reordered.transactions.commit.slot;
await assert.rejects(verifyTraceCanary(reordered), /slot does not match/i);

const alteredCommitment = structuredClone(exact);
alteredCommitment.evidenceSha256 = '0'.repeat(64);
await assert.rejects(verifyTraceCanary(alteredCommitment), /evidence digest differs/i);

console.log('Replayed signed Trace canaries and rejected mismatched commitments, signatures, order, and observations.');
