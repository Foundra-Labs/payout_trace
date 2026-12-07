import { createHash, createPublicKey, verify } from 'node:crypto';
import {
  address,
  getAddressEncoder,
  getBase58Encoder,
  getCompiledTransactionMessageDecoder,
  getSignatureFromTransaction,
  getTransactionDecoder,
  signature,
} from '@solana/kit';

export const PLAN_FORMAT = 'foundra-settlement-plan/v1';
export const MEMO_PROGRAM = 'MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr';
const SYSTEM_PROGRAM = '11111111111111111111111111111111';
const MAX_U64 = (1n << 64n) - 1n;
const MAX_CLAIMS = 10_000;
const MAX_PLAN_BYTES = 2 * 1024 * 1024;
const ED25519_SPKI_HEADER = Buffer.from('302a300506032b6570032100', 'hex');
const base58 = getBase58Encoder();
const addresses = getAddressEncoder();
const transactionDecoder = getTransactionDecoder();
const messageDecoder = getCompiledTransactionMessageDecoder();

function requireValid(condition, message) {
  if (!condition) throw new Error(message);
}

function decodeBase64(value, maxBytes, label) {
  requireValid(typeof value === 'string' && value.length <= Math.ceil(maxBytes / 3) * 4,
    `Invalid ${label} size or encoding.`);
  const bytes = Buffer.from(value, 'base64');
  requireValid(bytes.length > 0 && bytes.length <= maxBytes && bytes.toString('base64') === value,
    `Invalid ${label} encoding.`);
  return bytes;
}

function parseU64(value, label) {
  requireValid(typeof value === 'string' && /^(0|[1-9][0-9]{0,19})$/.test(value),
    `${label} must be a decimal u64 string.`);
  const result = BigInt(value);
  requireValid(result <= MAX_U64, `${label} exceeds u64.`);
  return result;
}

function readRpcU64(value, label) {
  requireValid(typeof value === 'bigint' || Number.isSafeInteger(value), `Invalid ${label}.`);
  const result = BigInt(value);
  requireValid(result >= 0n && result <= MAX_U64, `Invalid ${label}.`);
  return result;
}

function isHash(value) {
  return typeof value === 'string' && /^[0-9a-f]{64}$/.test(value);
}

function verifyEd25519(signer, message, signatureBytes) {
  if (signatureBytes?.length !== 64) return false;
  const key = createPublicKey({
    key: Buffer.concat([ED25519_SPKI_HEADER, addresses.encode(address(signer))]),
    format: 'der',
    type: 'spki',
  });
  return verify(null, message, key, signatureBytes);
}

export function planSigningBytes(planBytes) {
  return Buffer.concat([Buffer.from(`${PLAN_FORMAT}\0`), planBytes]);
}

export function planDigest(planBytes) {
  return createHash('sha256').update(planSigningBytes(planBytes)).digest('hex');
}

export function payoutMemo(digest, index) {
  return Buffer.from(`foundra-settlement/v1/${digest}/${index}`);
}

function authenticatePlan(evidence, { publisher, termsHash, resolutionHash }) {
  requireValid(isHash(termsHash) && isHash(resolutionHash), 'Supply the agreed terms and resolution hashes.');
  const bytes = decodeBase64(evidence.plan, MAX_PLAN_BYTES, 'plan');
  const planSignature = base58.encode(signature(evidence.planSignature));
  requireValid(verifyEd25519(publisher, planSigningBytes(bytes), planSignature),
    'Plan signature does not match the trusted publisher.');
  const plan = JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(bytes));
  requireValid(plan?.format === PLAN_FORMAT, 'Unsupported plan format.');
  requireValid(plan.termsHash === termsHash, 'Plan does not match the agreed market terms.');
  requireValid(plan.resolutionHash === resolutionHash, 'Plan does not match the accepted resolution.');
  requireValid(typeof plan.genesisHash === 'string' && /^[1-9A-HJ-NP-Za-km-z]{20,64}$/.test(plan.genesisHash),
    'Invalid plan genesis hash.');

  const vault = address(plan.vault);
  const pot = parseU64(plan.pot, 'Pot');
  const weight = parseU64(plan.totalWeight, 'Winning weight');
  const initialVault = parseU64(plan.initialVault, 'Initial vault balance');
  requireValid(weight > 0n && initialVault >= pot, 'Invalid winning weight or starting vault balance.');
  requireValid(Array.isArray(plan.claims) && plan.claims.length > 0 && plan.claims.length <= MAX_CLAIMS,
    `Plan must contain 1 to ${MAX_CLAIMS} claims.`);
  requireValid(Array.isArray(evidence.transactions) && evidence.transactions.length === plan.claims.length,
    'Supply one transaction signature per ordered claim.');

  const ids = evidence.transactions.map(value => signature(value));
  requireValid(new Set(ids).size === ids.length, 'Payout transactions must be distinct.');
  let cursor = 0n;
  const claims = plan.claims.map(({ stop, recipient }, index) => {
    const end = parseU64(stop, `Claim ${index} end`);
    requireValid(cursor < end && end <= weight, `Invalid interval in claim ${index}.`);
    requireValid(address(recipient) !== vault, `The vault cannot receive claim ${index}.`);
    const claim = { start: cursor.toString(), stop, recipient };
    cursor = end;
    return claim;
  });
  requireValid(cursor === weight, 'The plan does not cover the winning-weight range.');

  return { digest: planDigest(bytes), plan, claims, ids };
}

function readPayout(result, id, vault, recipient, expectedMemo) {
  requireValid(result?.meta?.err === null && result.transaction?.[1] === 'base64',
    'A successful finalized transaction is required.');
  const tx = transactionDecoder.decode(decodeBase64(result.transaction[0], 1232, 'wire transaction'));
  requireValid(getSignatureFromTransaction(tx) === id, 'Transaction signature reference does not match.');
  const message = messageDecoder.decode(tx.messageBytes);
  requireValid((message.version === 'legacy' || message.version === 0) && !message.addressTableLookups?.length,
    'Only legacy and v0 transfers without address tables are supported.');
  const accounts = message.staticAccounts;
  const vaultIndex = accounts.indexOf(vault);
  const recipientIndex = accounts.indexOf(recipient);
  const signers = accounts.slice(0, message.header.numSignerAccounts);
  requireValid(new Set(accounts).size === accounts.length && vaultIndex > 0 &&
    recipientIndex > 0 && signers.includes(vault), 'The vault must sign and a separate account must pay the fee.');
  requireValid(signers.length === message.header.numSignerAccounts &&
    signers.every(signer => verifyEd25519(signer, tx.messageBytes, tx.signatures[signer])),
    'Invalid wire transaction signature.');

  const [transfer, memo] = message.instructions;
  requireValid(message.instructions.length === 2 && accounts[transfer?.programAddressIndex] === SYSTEM_PROGRAM &&
    accounts[memo?.programAddressIndex] === MEMO_PROGRAM, 'Expected a System Program transfer followed by a memo.');
  const accountIndices = transfer.accountIndices;
  const data = Buffer.from(transfer.data ?? []);
  requireValid(accountIndices?.length === 2 && accountIndices[0] === vaultIndex && accountIndices[1] === recipientIndex &&
    data.length === 12 && data.readUInt32LE(0) === 2, 'Transfer accounts or instruction do not match the signed plan.');
  requireValid(!memo.accountIndices?.length && Buffer.from(memo.data ?? []).equals(expectedMemo),
    'Transaction memo does not commit to this plan and claim.');

  const { preBalances, postBalances } = result.meta;
  requireValid(preBalances?.length === accounts.length && postBalances?.length === accounts.length,
    'Transaction balance metadata does not match its account list.');
  const vaultBefore = readRpcU64(preBalances[vaultIndex], 'vault pre-balance');
  const vaultAfter = readRpcU64(postBalances[vaultIndex], 'vault post-balance');
  const recipientBefore = readRpcU64(preBalances[recipientIndex], 'recipient pre-balance');
  const recipientAfter = readRpcU64(postBalances[recipientIndex], 'recipient post-balance');
  const amount = data.readBigUInt64LE(4);
  requireValid(vaultBefore === vaultAfter + amount && recipientAfter === recipientBefore + amount,
    'Balance changes do not match the signed transfer amount.');
  return { vaultBefore, vaultAfter, recipientBefore, recipientAfter };
}

/** Turn a signed plan and finalized transaction references into the Lean verifier's manifest. */
export async function collectSettlement(evidence, expected, rpc) {
  const { digest, plan, claims: planClaims, ids } = authenticatePlan(evidence, expected);
  const genesis = await rpc.getGenesisHash().send({ abortSignal: AbortSignal.timeout(10_000) })
    .catch(() => { throw new Error('Unable to read the configured RPC genesis hash.'); });
  requireValid(genesis === plan.genesisHash, 'RPC genesis hash does not match the signed plan.');

  const claims = [];
  let lastSlot = 0n;
  for (const [index, { start, stop, recipient }] of planClaims.entries()) {
    const result = await rpc.getTransaction(ids[index], {
      commitment: 'finalized', encoding: 'base64', maxSupportedTransactionVersion: 0,
    }).send({ abortSignal: AbortSignal.timeout(10_000) })
      .catch(() => { throw new Error(`Unable to read finalized transaction for claim ${index}.`); });
    requireValid(result, `Finalized transaction is unavailable for claim ${index}.`);
    const slot = readRpcU64(result.slot, 'finalized slot');
    requireValid(slot >= lastSlot, 'Payout transaction slots are out of order.');
    lastSlot = slot;
    const balances = readPayout(result, ids[index], plan.vault, recipient, payoutMemo(digest, index));
    claims.push({ start, stop, ...balances });
  }
  return { planSha256: digest, manifest: { pot: plan.pot, totalWeight: plan.totalWeight,
    initialVault: plan.initialVault, claims } };
}
