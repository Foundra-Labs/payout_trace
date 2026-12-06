import Foundra.PoolAllocation

set_option warningAsError true

open LeanSVM

namespace Foundra.Trace

@[inline] def balanceMatches (before after amount : UInt64) : Bool :=
  decide (after ≤ before) && (before - after == amount)

theorem balanceMatchesExact {before after amount : UInt64}
    (matched : balanceMatches before after amount = true) :
    before.toNat = after.toNat + amount.toNat := by
  have ⟨ordered, difference⟩ := Bool.and_eq_true_iff.mp matched
  have hOrdered : after ≤ before := of_decide_eq_true ordered
  have hDifference : before - after = amount := beq_iff_eq.mp difference
  have exactAmount := UInt64.toNat_sub_of_le before after hOrdered
  rw [hDifference] at exactAmount
  have orderNat := UInt64.le_iff_toNat_le.mp hOrdered
  omega

@[inline] def payoutFindings (expected vaultBefore vaultAfter receiverBefore receiverAfter : UInt64) : UInt64 :=
  if balanceMatches vaultBefore vaultAfter expected then
    if balanceMatches receiverAfter receiverBefore expected then 0 else 2
  else
    if balanceMatches receiverAfter receiverBefore expected then 1 else 3

theorem noFindingsMeansExactTransfer {expected vaultBefore vaultAfter receiverBefore receiverAfter : UInt64}
    (passed : payoutFindings expected vaultBefore vaultAfter receiverBefore receiverAfter = 0) :
    vaultBefore.toNat = vaultAfter.toNat + expected.toNat ∧
      receiverAfter.toNat = receiverBefore.toNat + expected.toNat := by
  unfold payoutFindings at passed
  split at passed
  · rename_i debited
    split at passed
    · rename_i credited
      exact ⟨balanceMatchesExact debited, balanceMatchesExact credited⟩
    · contradiction
  · split at passed <;> contradiction

-- Inputs are checked against finalized transaction metadata by the read-only Trace collector.
def payoutEntrypoint (input : Ptr) : SolanaM Unit := do
  let count ← Input.numAccounts input
  SolanaM.require (count == 0) Err.invalidArgument
  let (ix, _) ← Input.parse0 input
  SolanaM.require (ix.len == 64) Err.invalidInstructionData
  let pot ← loadU64 ix.ptr 0
  let winningStake ← loadU64 ix.ptr 8
  let start ← loadU64 ix.ptr 16
  let stop ← loadU64 ix.ptr 24
  let vaultBefore ← loadU64 ix.ptr 32
  let vaultAfter ← loadU64 ix.ptr 40
  let receiverBefore ← loadU64 ix.ptr 48
  let receiverAfter ← loadU64 ix.ptr 56
  let expected ← PoolAllocation.quote pot winningStake start stop
  let flags := payoutFindings expected vaultBefore vaultAfter receiverBefore receiverAfter
  let result ← stackAlloc 16
  storeU64 result 0 expected
  storeU64 result 8 flags
  setReturnData result 16

end Foundra.Trace
