import { spawnSync } from 'node:child_process';
import { readFile, stat } from 'node:fs/promises';
import { fileURLToPath } from 'node:url';
import { createSolanaRpc } from '@solana/kit';
import { collectSettlement } from './settlement-evidence.mjs';

try {
  const [path, publisher, termsHash, resolutionHash, ...extra] = process.argv.slice(2);
  const rpcUrl = process.env.FOUNDRA_SETTLEMENT_RPC_URL;
  if (!path || !publisher || !termsHash || !resolutionHash || extra.length || !rpcUrl) {
    throw new Error('Set FOUNDRA_SETTLEMENT_RPC_URL and pass the evidence file, publisher, terms hash and resolution hash.');
  }
  const file = await stat(path);
  if (!file.isFile() || file.size > 5 * 1024 * 1024) throw new Error('Evidence must be a file of at most 5 MiB.');
  const evidence = JSON.parse(await readFile(path, 'utf8'));
  const result = await collectSettlement(evidence, { publisher, termsHash, resolutionHash }, createSolanaRpc(rpcUrl));
  const verifier = fileURLToPath(new URL('./.lake/build/bin/verify-settlement', import.meta.url));
  const run = spawnSync(verifier, ['-'], {
    input: JSON.stringify(result.manifest, (_, value) => typeof value === 'bigint' ? value.toString() : value),
    encoding: 'utf8',
  });
  if (run.error) throw new Error('Unable to start the Lean verifier. Run lake build first.');
  if (![0, 1].includes(run.status)) throw new Error(run.stderr.trim() || 'Lean verifier failed.');
  console.log(JSON.stringify({ planSha256: result.planSha256, termsHash, resolutionHash, ...JSON.parse(run.stdout) }));
  process.exitCode = run.status;
} catch (error) {
  console.error(`Evidence rejected: ${error.message}`);
  process.exitCode = 2;
}
