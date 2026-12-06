import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import test from 'node:test';
import { verifyTraceCanary } from './trace-canary.mjs';

const checks = [
  ['exact-payout', '400000', true],
  ['one-lamport-short', '399999', false],
];

for (const [name, observedLamports, rulePassed] of checks) {
  test(`replays the published ${name} fixture`, async () => {
    const bundle = JSON.parse(readFileSync(new URL(`./fixtures/${name}.json`, import.meta.url), 'utf8'));
    const replay = await verifyTraceCanary(bundle);
    assert.equal(replay.verified, true);
    assert.equal(replay.expectedLamports, '400000');
    assert.equal(replay.observedLamports, observedLamports);
    assert.equal(replay.rulePassed, rulePassed);
  });
}
