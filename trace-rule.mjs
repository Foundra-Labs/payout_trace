import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import {
  appendTransactionMessageInstructions, createTransactionMessage, generateKeyPairSigner, lamports, pipe,
  setTransactionMessageFeePayerSigner, signTransactionMessageWithSigners,
} from '@solana/kit';
import { FailedTransactionMetadata, LiteSVM } from 'litesvm';

const WORDS = ['pot', 'winningStake', 'start', 'stop', 'vaultBefore', 'vaultAfter', 'recipientBefore', 'recipientAfter'];
const MAX_U64 = (1n << 64n) - 1n;

export function readTraceRuleBinary() {
  return readFileSync(new URL('./build/payout-trace.so', import.meta.url));
}

export async function runTraceRule(samples) {
  const binary = readTraceRuleBinary();
  const svm = new LiteSVM();
  const [program, payer] = await Promise.all([generateKeyPairSigner(), generateKeyPairSigner()]);
  svm.addProgram(program.address, binary);
  svm.airdrop(payer.address, lamports(50_000_000n));

  const results = [];
  for (const sample of samples) {
    const values = WORDS.map(field => {
      const value = sample[field];
      if (typeof value !== 'bigint' || value < 0n || value > MAX_U64) throw new Error(`Invalid u64 field ${field}.`);
      return value;
    });
    const data = Buffer.alloc(WORDS.length * 8);
    values.forEach((value, index) => data.writeBigUInt64LE(value, index * 8));
    const tx = await pipe(createTransactionMessage({ version: 0 }),
      message => setTransactionMessageFeePayerSigner(payer, message),
      message => svm.setTransactionMessageLifetimeUsingLatestBlockhash(message),
      message => appendTransactionMessageInstructions([{ programAddress: program.address, accounts: [], data }], message),
      signTransactionMessageWithSigners);
    const result = svm.sendTransaction(tx);
    assert.ok(!(result instanceof FailedTransactionMetadata), result.toString());
    svm.expireBlockhash();
    const bytes = Buffer.from(result.returnData().data());
    assert.equal(bytes.length, 16);
    const expected = bytes.readBigUInt64LE(0);
    const flags = bytes.readBigUInt64LE(8);
    assert.ok(flags <= 3n, 'Unexpected Trace rule flags.');
    results.push({ input: Object.fromEntries(WORDS.map((field, index) => [field, values[index].toString()])),
      expectedLamports: expected.toString(), vaultDebitLamports: (sample.vaultBefore - sample.vaultAfter).toString(),
      recipientCreditLamports: (sample.recipientAfter - sample.recipientBefore).toString(),
      vaultMatches: (flags & 1n) === 0n, recipientMatches: (flags & 2n) === 0n,
      passed: flags === 0n, computeUnits: Number(result.computeUnitsConsumed()) });
  }
  return { programSha256: createHash('sha256').update(binary).digest('hex'), results };
}
