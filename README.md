# Foundra Payout Proof

A standalone Lean 4 library for checking exact vault debits and recipient credits in Solana payout evidence. It uses `UInt64` lamport balances and requires only the pinned Lean toolchain.

## Build

Install [Lean through elan](https://lean-lang.org/install/), then run `lake build` from the repository root. To check the theorem's axiom dependencies, run the following.

```sh
printf 'import FoundraPayoutProof\n#print axioms Foundra.PayoutProof.noFindingsMeansExactTransfer\n' |
  lake env lean --stdin
```

## Use the proof

```lean
import FoundraPayoutProof

open Foundra.PayoutProof

#eval payoutFindings 400000 1000000 600000 0 400000 -- 0
#eval payoutFindings 400000 1000000 600001 0 399999 -- 3
```

`payoutFindings` sets bit 0 for a mismatched debit and bit 1 for a mismatched credit. `noFindingsMeansExactTransfer` proves that a zero result entails the following equalities over natural numbers.

```text
vault before    = vault after      + expected payout
recipient after = recipient before + expected payout
```

The caller supplies the expected amount and the before-and-after balances. The caller verifies how the amount was calculated and where those balances came from.

This package is MIT-licensed. The balance rule and theorem were extracted from [Foundra Payout Trace v0.1.0](https://github.com/Foundra-Labs/payout_trace/releases/tag/v0.1.0), which has its own release terms and includes the signed Solana replay examples.
