import Lean

set_option warningAsError true

namespace Foundra.PayoutProof

/-- Check an exact decrease without letting unsigned subtraction wrap. -/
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

/-- Report a mismatched vault debit with bit 0 and a mismatched recipient credit with bit 1. -/
@[inline] def payoutFindings (expected vaultBefore vaultAfter receiverBefore receiverAfter : UInt64) : UInt64 :=
  if balanceMatches vaultBefore vaultAfter expected then
    if balanceMatches receiverAfter receiverBefore expected then 0 else 2
  else
    if balanceMatches receiverAfter receiverBefore expected then 1 else 3

/-- A payout with no findings has the exact debit and credit over natural-number balances. -/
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

end Foundra.PayoutProof
