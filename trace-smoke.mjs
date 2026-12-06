import assert from 'node:assert/strict';
import { runTraceRule } from './trace-rule.mjs';

const sample = { pot: 400_000n, winningStake: 120_000n, start: 0n, stop: 120_000n,
  vaultBefore: 402_000n, vaultAfter: 2_000n, recipientBefore: 200_000n, recipientAfter: 600_000n };
const max = (1n << 64n) - 1n;
const { results } = await runTraceRule([
  sample, { ...sample, recipientAfter: 599_999n }, { ...sample, vaultAfter: 1_999n },
  { ...sample, vaultAfter: sample.vaultBefore + 1n, recipientAfter: sample.recipientBefore - 1n },
  { ...sample, pot: 101n, winningStake: 3n, start: 1n, stop: 2n,
    vaultBefore: 34n, vaultAfter: 0n, recipientBefore: 0n, recipientAfter: 34n },
  { ...sample, pot: max, winningStake: 1n, stop: 1n, vaultBefore: max, vaultAfter: 0n,
    recipientBefore: 0n, recipientAfter: max },
]);
assert.deepEqual(results.map(result => [result.expectedLamports, result.vaultMatches, result.recipientMatches]), [
  ['400000', true, true], ['400000', true, false], ['400000', false, true], ['400000', false, false],
  ['34', true, true], [max.toString(), true, true],
]);
await assert.rejects(runTraceRule([{ ...sample, start: 2n, stop: 1n }]));
await assert.rejects(runTraceRule([{ ...sample, winningStake: -1n }]), /invalid u64/i);
console.log('Trace certified rule checked exact transfers, rounding, malformed inputs, and balance mismatches.');
