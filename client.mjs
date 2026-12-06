import { createHash } from 'node:crypto';
import { AccountRole, getAddressDecoder } from '@solana/kit';

export const RECEIPT_ACCOUNT_SIZE = 72;
const VERSION = 1n;

function receiptDigest(receiptBytes) {
  return createHash('sha256').update(receiptBytes).digest();
}

export function publishReceiptInstruction(programAddress, receipt, publisher, receiptBytes) {
  if (receipt.address === publisher.address) throw new Error('Use distinct receipt and publisher accounts.');
  return {
    programAddress,
    accounts: [
      { address: receipt.address, role: AccountRole.WRITABLE_SIGNER, signer: receipt },
      { address: publisher.address, role: AccountRole.READONLY_SIGNER, signer: publisher },
    ],
    data: receiptDigest(receiptBytes),
  };
}

export function decodeReceiptAccount(data) {
  const bytes = Buffer.from(data);
  if (bytes.length !== RECEIPT_ACCOUNT_SIZE || bytes.readBigUInt64LE(0) !== VERSION) {
    throw new Error('Expected a sealed Foundra receipt account.');
  }
  return {
    publisher: getAddressDecoder().decode(bytes.subarray(8, 40)),
    digest: bytes.subarray(40, 72).toString('hex'),
  };
}

export function verifyReceiptAnchor(account, programAddress, publisher, receiptBytes) {
  if (!account?.exists || account.programAddress !== programAddress || account.executable) return false;
  const data = Buffer.from(account.data);
  if (data.length !== RECEIPT_ACCOUNT_SIZE || data.readBigUInt64LE(0) !== VERSION) return false;
  const anchor = decodeReceiptAccount(data);
  return anchor.publisher === publisher && anchor.digest === receiptDigest(receiptBytes).toString('hex');
}
