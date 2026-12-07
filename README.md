# Foundra Payout Trace

A Lean 4 payout check with two replayable Solana payout cases. Both examples have valid signatures. One pays **400,000 lamports** as agreed. The other pays **399,999 lamports** and fails the payout rule.

## Claim

[`noFindingsMeansExactTransfer`](Foundra/Trace.lean) proves that a zero-findings result entails both of these equalities over natural-number balances.

```text
vault before     = vault after      + expected payout
recipient after  = recipient before + expected payout
```

The executable computes the expected payout from the supplied pool and position interval, then checks the vault debit and recipient credit. The theorem concerns those checked balances and the expected amount. The synthetic replay verifies signatures, the committed inputs and binary hashes, and the observed balance changes in LiteSVM.

The plan receipt commits to the exact payout rule, input interval, and participant addresses before transfer. The transfer memo binds it to that plan. An evidence receipt then binds the executed transfer and computed outcome to the plan. A reviewer can reproduce both receipts and the result using the shipped test bundles.

## Reproduce

Install Node.js 24 or newer and Lean via [elan](https://github.com/leanprover/elan). The repository pins Lean 4.36.0 and LeanSVM revision `b76768f`.

```sh
npm ci
npm run build
sha256sum -c SHA256SUMS
npm test
npm run verify -- fixtures/exact-payout.json
npm run verify -- fixtures/one-lamport-short.json
```

`verified: true` means the evidence replays. `rulePassed: true` means the replayed payout satisfies the rule. In the short case, the evidence verifies and `rulePassed` is `false`. The tests also cover rounding, reversed balance changes, and altered evidence. Everything runs in a local VM with synthetic balances and disposable signing keys.

The kernel’s axiom check for `noFindingsMeansExactTransfer` reports `propext`, `Classical.choice`, and `Quot.sound`. The reproduction workflow prints that check alongside the binary hashes and replay results.

Generate fresh synthetic samples with `npm run generate -- build/trace-canaries`. For a read-only reconstruction of a historical Aura devnet payout, see the [Foundra Trace report](https://foundralabs.com/trace/).

## Source and permissions

Copyright © 2026 Foundra Labs LLC. Foundra Labs LLC permits building and running this release to verify the published claims. [`FoundraReceiptAnchor.lean`](FoundraReceiptAnchor.lean) and [`client.mjs`](client.mjs) come from the public [Receipt Anchor repository](https://github.com/Foundra-Labs/receipt_anchor) and carry its [MIT notice](LICENSES/Receipt-Anchor-MIT.txt).

## Contribute

Open an issue to share a reproducibility result or propose a focused change in a pull request from your fork. Include the release tag or commit, the command you ran, and the expected and observed results. Use the instructions for [Payout Trace](#reproduce) or [Settlement Proof](https://github.com/Foundra-Labs/payout_trace/tree/settlement-proof-v0.2.0#reproduce). Use the release's published fixtures or public devnet records. Maintainers review pull requests and handle releases.

Send vulnerability reports through the [security policy](SECURITY.md).
