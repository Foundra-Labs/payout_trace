import FoundraPayoutProof

set_option warningAsError true

namespace Foundra.SettlementProof

open Foundra.PayoutProof

structure Claim where
  start : UInt64
  stop : UInt64
  vaultBefore : UInt64
  vaultAfter : UInt64
  recipientBefore : UInt64
  recipientAfter : UInt64
  deriving Lean.FromJson

structure Settlement where
  pot : UInt64
  totalWeight : UInt64
  initialVault : UInt64
  claims : List Claim
  deriving Lean.FromJson

/-- Cumulative allocation at a position boundary. Nat arithmetic keeps the product exact. -/
def cumulative (pot totalWeight boundary : Nat) : Nat :=
  pot * boundary / totalWeight

def payoutAmount (pot totalWeight start stop : Nat) : Nat :=
  cumulative pot totalWeight stop - cumulative pot totalWeight start

private theorem cumulativeMono (pot totalWeight : Nat) {start stop : Nat} (ordered : start ≤ stop) :
    cumulative pot totalWeight start ≤ cumulative pot totalWeight stop :=
  Nat.div_le_div_right (Nat.mul_le_mul_left pot ordered)

/-- Dividing a position at a shared boundary preserves its combined payout. -/
theorem splitPreservesPayout (pot totalWeight start middle stop : Nat)
    (first : start ≤ middle) (second : middle ≤ stop) :
    payoutAmount pot totalWeight start middle + payoutAmount pot totalWeight middle stop =
      payoutAmount pot totalWeight start stop := by
  have left := cumulativeMono pot totalWeight first
  have right := cumulativeMono pot totalWeight second
  unfold payoutAmount
  omega

/-- A complete walk partitions the interval and links each vault balance to the next debit. -/
inductive CompleteWalk (totalWeight : Nat) : Nat → UInt64 → List Claim → Prop where
  | done (vault : UInt64) : CompleteWalk totalWeight totalWeight vault []
  | next {cursor : Nat} {vault : UInt64} {claim : Claim} {rest : List Claim}
      (starts : claim.start.toNat = cursor) (advances : cursor < claim.stop.toNat)
      (within : claim.stop.toNat ≤ totalWeight) (links : claim.vaultBefore = vault)
      (tail : CompleteWalk totalWeight claim.stop.toNat claim.vaultAfter rest) :
      CompleteWalk totalWeight cursor vault (claim :: rest)

def endingVault (vault : UInt64) : List Claim → UInt64
  | [] => vault
  | claim :: rest => endingVault claim.vaultAfter rest

private def checkFrom (pot totalWeight cursor : Nat) (vault : UInt64) : List Claim → Bool
  | [] => cursor == totalWeight
  | claim :: rest =>
    let amount := payoutAmount pot totalWeight cursor claim.stop.toNat
    decide (claim.start.toNat = cursor ∧ cursor < claim.stop.toNat ∧
      claim.stop.toNat ≤ totalWeight ∧ claim.vaultBefore = vault ∧ amount < UInt64.size) &&
      (payoutFindings (UInt64.ofNat amount) claim.vaultBefore claim.vaultAfter
        claim.recipientBefore claim.recipientAfter == 0) &&
      checkFrom pot totalWeight claim.stop.toNat claim.vaultAfter rest

def verifySettlement (settlement : Settlement) : Bool :=
  decide (0 < settlement.totalWeight.toNat) &&
    checkFrom settlement.pot.toNat settlement.totalWeight.toNat 0 settlement.initialVault settlement.claims

def ExactPayout (pot totalWeight : Nat) (claim : Claim) : Prop :=
  let amount := payoutAmount pot totalWeight claim.start.toNat claim.stop.toNat
  claim.vaultBefore.toNat = claim.vaultAfter.toNat + amount ∧
    claim.recipientAfter.toNat = claim.recipientBefore.toNat + amount

private theorem checkFromSound (pot totalWeight cursor : Nat) (vault : UInt64) (claims : List Claim)
    (accepted : checkFrom pot totalWeight cursor vault claims = true) :
    CompleteWalk totalWeight cursor vault claims ∧
    vault.toNat + cumulative pot totalWeight cursor =
      (endingVault vault claims).toNat + cumulative pot totalWeight totalWeight ∧
    ∀ claim ∈ claims, ExactPayout pot totalWeight claim := by
  induction claims generalizing cursor vault with
  | nil =>
    have finished : cursor = totalWeight := by simpa [checkFrom] using accepted
    subst cursor
    simp [endingVault, CompleteWalk.done]
  | cons claim rest ih =>
    simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at accepted
    obtain ⟨⟨⟨start, advances, within, links, fits⟩, transfer⟩, remaining⟩ := accepted
    obtain ⟨covered, settled, exactTail⟩ := ih claim.stop.toNat claim.vaultAfter remaining
    obtain ⟨debit, credit⟩ := noFindingsMeansExactTransfer transfer
    rw [UInt64.toNat_ofNat_of_lt' fits] at debit credit
    have boundary := cumulativeMono pot totalWeight (Nat.le_of_lt advances)
    refine ⟨CompleteWalk.next start advances within links covered, ?_, ?_⟩
    · rw [links] at debit
      simp only [endingVault]
      unfold payoutAmount at debit
      omega
    · intro row contained
      rcases List.mem_cons.mp contained with same | tail
      · subst row
        simpa only [ExactPayout, start] using And.intro debit credit
      · exact exactTail row tail

/-- Passing evidence covers every winning position, pays every row exactly and spends the whole pot. -/
theorem acceptedSettlementAccountsForPot (settlement : Settlement)
    (accepted : verifySettlement settlement = true) :
    CompleteWalk settlement.totalWeight.toNat 0 settlement.initialVault settlement.claims ∧
    settlement.initialVault.toNat = (endingVault settlement.initialVault settlement.claims).toNat +
      settlement.pot.toNat ∧
    ∀ claim ∈ settlement.claims, ExactPayout settlement.pot.toNat settlement.totalWeight.toNat claim := by
  obtain ⟨positive, passed⟩ := (Bool.and_eq_true_iff.mp accepted)
  have nonzero : 0 < settlement.totalWeight.toNat := of_decide_eq_true positive
  obtain ⟨covered, settled, exactRows⟩ := checkFromSound _ _ _ _ _ passed
  have wholePot := Nat.mul_div_cancel settlement.pot.toNat nonzero
  simp only [cumulative, Nat.mul_zero, Nat.zero_div, Nat.add_zero, wholePot] at settled
  exact ⟨covered, settled, exactRows⟩

end Foundra.SettlementProof
