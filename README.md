# Foundra Settlement Proof

Verify an entire Solana pool payout against one settlement rule. Lean proves that a passing settlement covers the supplied winning-weight range exactly once, links successive vault balances, credits each payout exactly, and accounts for the whole pot. Splitting a position at a shared boundary preserves its combined payout.

## Reproduce

Install [Lean through elan](https://lean-lang.org/install/) and Node.js 24 or later. The proof uses Lean 4.36.0 and the pinned MIT [Foundra Payout Proof](https://github.com/Foundra-Labs/payout_trace/tree/payout-proof-v0.1.0).

```sh
git clone --branch settlement-proof-v0.2.0 https://github.com/Foundra-Labs/payout_trace.git foundra-settlement-proof
cd foundra-settlement-proof
lake build
npm ci --ignore-scripts
npm test
lake exe verify-settlement fixtures/complete.json
```

The demo executes signed Solana System Program transfers in LiteSVM and returns their wire bytes and observed balances through a mock finalized RPC. The complete batch pays **10,000,003 lamports** across three winners. The second batch executes valid signed transfers but pays the final winner one lamport short, so the Lean verifier rejects it. The tests also exercise revised terms, substituted transactions, missing or overlapping intervals, maximum `u64` inputs, and a 10,000-claim synthetic manifest.

## Verification rule

A claim over a winning interval `[start, stop)` receives `floor(pot × stop / totalWeight) − floor(pot × start / totalWeight)`. The difference of cumulative allocations makes adjacent payouts add up exactly, even when some individual claims round down. Lean uses natural-number intermediates to avoid overflow in the product.

The JSON manifest supplies the pot, total winning weight, starting vault balance, and ordered claims. Each claim supplies its two interval boundaries and the before-and-after vault and recipient balances. All input values are unsigned 64-bit integers. Use decimal strings to preserve exact values when producing the manifest in JavaScript. [Example manifest](fixtures/complete.json)

The executable returns JSON with an `accepted` flag, claim count, pot, and ending balance read from the supplied evidence. Exit code 0 means accepted, 1 means the evidence fails the rule, and 2 means the input could not be read as a settlement. The Lean proof guarantees accounting against the supplied manifest.

## Verify signed settlement evidence

Get the agreed terms hash, the accepted resolution hash, and the trusted plan publisher's Solana address from the market's own records. Run the read-only evidence command using an RPC you trust for finalized transaction metadata.

```sh
npm run verify:evidence -- evidence.json "$PUBLISHER" "$TERMS_HASH" "$RESOLUTION_HASH"
```

Set `FOUNDRA_SETTLEMENT_RPC_URL` to a Solana RPC with the required transaction history. The command reads the genesis hash and requests each listed transaction at `finalized`. It checks the plan signature, wire signatures, instruction accounts, plan memo, and consistency between the signed transfer amount and the returned balances. It sends the resulting manifest to Lean. The RPC supplies finality and balances. The independently obtained market records supply the terms, resolution, and authority of the publisher. The tool needs no private key and submits no transactions.

The evidence file has `plan`, `planSignature`, and `transactions`. `plan` is standard base64 of the exact UTF-8 JSON bytes. The signed plan contains `format` (`foundra-settlement-plan/v1`), `genesisHash`, `termsHash`, `resolutionHash`, `vault`, `pot`, `totalWeight`, `initialVault`, and `claims`. Each claim supplies `recipient` and the exclusive `stop` boundary. All `u64` amounts and bounds in the plan are decimal strings. Both external hashes are lowercase SHA-256 hex strings.

The plan publisher signs the exact bytes prefixed by `foundra-settlement-plan/v1` followed by a NUL byte. `planSignature` is the base58 Ed25519 signature. `transactions` is the ordered list of finalized transaction signatures, one per claim. Each payout transaction contains a System Program transfer from the signing vault, a separate fee payer, and the Memo instruction `foundra-settlement/v1/<plan SHA-256>/<zero-based claim index>`. Compute the plan SHA-256 over the same prefixed bytes. The reader supports legacy and v0 messages without address table lookups and plans of up to 10,000 claims.

For a peer-to-peer market, both wallets should commit to the same terms hash before locking funds. Terms should state the observation window, evidence source, which revision of a mutable source counts, how corrections and disputes work, and the refund rule if evidence is unavailable. The resolution hash should reference the evidence accepted under those terms. The verifier checks those references and the payouts. Determining the outcome under the market terms and recording each participant's agreement are responsibilities of the market protocol.

## Source permission

Copyright © 2026 Foundra Labs LLC. Foundra Labs LLC permits building and running this release to verify its published claims. The pinned Foundra Payout Proof dependency is available separately under MIT.
