# Foundra Settlement Proof

Verify an entire Solana pool payout against one settlement rule. Lean proves that a passing settlement covers the supplied winning-weight range exactly once, links successive vault balances, credits each payout exactly, and accounts for the whole pot. Splitting a position at a shared boundary preserves its combined payout.

## Reproduce

Install [Lean through elan](https://lean-lang.org/install/) and Node.js 24 or later. The proof uses Lean 4.36.0 and the pinned MIT [Foundra Payout Proof](https://github.com/Foundra-Labs/payout_trace/tree/payout-proof-v0.1.0).

```sh
git clone --branch settlement-proof-v0.1.0 https://github.com/Foundra-Labs/payout_trace.git foundra-settlement-proof
cd foundra-settlement-proof
lake build
npm ci --ignore-scripts
npm test
lake exe verify-settlement fixtures/complete.json
```

The demo executes two sets of signed Solana System Program transfers in LiteSVM. The complete batch pays **10,000,003 lamports** across three winners. The other batch executes valid signed transfers but pays the final winner one lamport short, so the Lean verifier rejects it. The tests also exercise missing and overlapping claims, a broken vault balance chain, maximum `u64` inputs, and a 10,000-claim synthetic manifest.

## Verification rule

A claim over a winning interval `[start, stop)` receives `floor(pot × stop / totalWeight) − floor(pot × start / totalWeight)`. The difference of cumulative allocations makes adjacent payouts add up exactly, even when some individual claims round down. Lean uses natural-number intermediates to avoid overflow in the product.

The JSON manifest supplies the pot, total winning weight, starting vault balance, and ordered claims. Each claim supplies its two interval boundaries and the before-and-after vault and recipient balances. All input values are unsigned 64-bit integers. Use decimal strings to preserve exact values when producing the manifest in JavaScript. [Example manifest](fixtures/complete.json)

The executable returns JSON with an `accepted` flag, claim count, pot, and ending balance read from the supplied evidence. Exit code 0 means accepted, 1 means the evidence fails the rule, and 2 means the input could not be read as a settlement. The proof guarantees accounting against the supplied manifest. A production caller must authenticate the winning intervals and finalized transactions, derive each balance from the right accounts, and choose the rule and position order before settlement. The demo runs without an RPC endpoint, live funds, or wallet credentials.

## Source permission

Copyright © 2026 Foundra Labs LLC. Foundra Labs LLC permits building and running this release to verify its published claims. The pinned Foundra Payout Proof dependency is available separately under MIT.
