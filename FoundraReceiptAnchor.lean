import LeanSVM.Verify.Layout
import LeanSVM.Verify.Specs

set_option warningAsError true

open LeanSVM LeanSVM.Verify

namespace Foundra.ReceiptAnchor

abbrev digestSize : UInt64 := 32
abbrev recordSize : UInt64 := 72
abbrev publisherOffset : UInt64 := 8
abbrev digestOffset : UInt64 := 40

@[inline] def requireSignatures (receipt publisher : AccountView) : SolanaM Unit := do
  AccountView.requireSigner receipt
  AccountView.requireSigner publisher

/-- Initialize the fixed-size record after account and instruction checks. -/
@[inline] def initializeRecord (receipt : AccountView) (publisherKey digest : Ptr) : SolanaM Unit := do
  let version ← AccountView.readDataU64 receipt 0
  SolanaM.require (version == 0) Err.accountAlreadyInitialized
  let data := AccountView.dataPtr receipt
  pubkeyCopy (data + publisherOffset) publisherKey
  pubkeyCopy (data + digestOffset) digest
  AccountView.writeDataU64 receipt 0 1

@[inline] def publish (receipt publisher : AccountView) (programId : Ptr) (ix : ByteSlice) : SolanaM Unit := do
  SolanaM.require (ix.len == digestSize) Err.invalidInstructionData
  AccountView.requireNonDup receipt
  AccountView.requireNonDup publisher
  requireSignatures receipt publisher
  AccountView.requireWritable receipt
  requireKeyEq (AccountView.ownerPtr receipt) programId Err.illegalOwner
  let size ← AccountView.dataLen receipt
  SolanaM.require (size == recordSize) Err.invalidAccountData
  initializeRecord receipt (AccountView.keyPtr publisher) ix.ptr

def entrypoint (input : Ptr) : SolanaM Unit := do
  let count ← Input.numAccounts input
  SolanaM.require (count == 2) Err.invalidArgument
  let (receipt, publisher, ix, programId) ← Input.parse2 input
  publish receipt publisher programId ix

theorem sealedRecordUnchanged (receipt publisherKey digest : Ptr) (state : SvmState)
    (sealed : state.readU64 (receipt + ABI.accDataOffset) ≠ 0) :
    SolanaM.runEntry (initializeRecord receipt publisherKey digest) state =
      (Err.accountAlreadyInitialized, state) := by
  simp [initializeRecord, AccountView.readDataU64, rawLoadU64, SolanaM.runEntry, Bind.bind,
    SolanaM.bind, SolanaM.require, SolanaM.fail, sealed]

theorem sealInstallsVersion (receipt publisherKey digest : Ptr) (state : SvmState)
    (empty : state.readU64 (receipt + ABI.accDataOffset) = 0) :
    let result := SolanaM.runEntry (initializeRecord receipt publisherKey digest) state
    result.1 = 0 ∧ result.2.readU64 (receipt + ABI.accDataOffset) = 1 := by
  simp [initializeRecord, AccountView.readDataU64, AccountView.writeDataU64, AccountView.dataPtr,
    pubkeyCopy, rawLoadU64, rawStoreU64, SolanaM.runEntry, Bind.bind, SolanaM.bind,
    SolanaM.require, SolanaM.pure, empty]

/-- A fresh record with the SVM's non-overlapping source buffers stores the complete
    publisher key and digest. `readPubkey` compares all four 64-bit words of each field. -/
theorem sealInstallsPublisherAndDigest (receipt publisherKey digest : Ptr) (state : SvmState)
    (empty : state.readU64 (AccountView.dataPtr receipt) = 0)
    (recordFits : (AccountView.dataPtr receipt).toNat + 72 ≤ 2 ^ 64)
    (publisherFits : publisherKey.toNat + 32 ≤ 2 ^ 64)
    (digestFits : digest.toNat + 32 ≤ 2 ^ 64)
    (publisherDisjoint : spansDisjoint (AccountView.dataPtr receipt) 72 publisherKey 32)
    (digestDisjoint : spansDisjoint (AccountView.dataPtr receipt) 72 digest 32) :
    let base := AccountView.dataPtr receipt
    let (code, after) := SolanaM.runEntry (initializeRecord receipt publisherKey digest) state
    code = 0 ∧ after.readU64 base = 1 ∧
      readPubkey after (base + publisherOffset) = readPubkey state publisherKey ∧
      readPubkey after (base + digestOffset) = readPubkey state digest := by
  let base := AccountView.dataPtr receipt
  change base.toNat + 72 ≤ 2 ^ 64 at recordFits
  have pubPos : (base + publisherOffset).toNat = base.toNat + 8 :=
    u64_add_toNat_noWrap (by change base.toNat + 8 < 2 ^ 64; omega)
  have digPos : (base + digestOffset).toNat = base.toNat + 40 :=
    u64_add_toNat_noWrap (by change base.toNat + 40 < 2 ^ 64; omega)
  have pubFits : (base + publisherOffset).toNat + 32 ≤ 2 ^ 64 := by omega
  have digFits : (base + digestOffset).toNat + 32 ≤ 2 ^ 64 := by omega
  have fieldDisjoint (field source : Ptr) (start : base.toNat ≤ field.toNat)
      (finish : field.toNat + 32 ≤ base.toNat + 72)
      (outside : spansDisjoint base 72 source 32) : spansDisjoint field 32 source 32 := by
    change base.toNat + 72 ≤ source.toNat ∨ source.toNat + 32 ≤ base.toNat at outside
    change field.toNat + 32 ≤ source.toNat ∨ source.toNat + 32 ≤ field.toNat
    omega
  have pubSource := fieldDisjoint (base + publisherOffset) publisherKey (by omega) (by omega)
    publisherDisjoint
  have digSource := fieldDisjoint (base + digestOffset) digest (by omega) (by omega) digestDisjoint
  let withPublisher := writePubkey state (base + publisherOffset) (readPubkey state publisherKey)
  have copyPublisher : pubkeyCopy (base + publisherOffset) publisherKey state = .ok () withPublisher :=
    (pubkeyCopy_ok_iff _ _ _ _ pubSource pubFits publisherFits).mpr rfl
  have digestStill : readPubkey withPublisher digest = readPubkey state digest := by
    exact readPubkey_writePubkey_disjoint _ _ _ _ pubFits digestFits
      (fieldDisjoint (base + publisherOffset) digest (by omega) (by omega) digestDisjoint)
  let withDigest := writePubkey withPublisher (base + digestOffset) (readPubkey state digest)
  have copyDigest : pubkeyCopy (base + digestOffset) digest withPublisher = .ok () withDigest :=
    (pubkeyCopy_ok_iff _ _ _ _ digSource digFits digestFits).mpr (by simp only [withDigest, digestStill])
  have run : initializeRecord receipt publisherKey digest state = .ok () (withDigest.writeU64 base 1) := by
    have ready : state.readU64 (receipt + (ABI.accDataOffset + 0)) = 0 := by
      simpa [AccountView.dataPtr] using empty
    simp only [initializeRecord, AccountView.readDataU64, rawLoadU64, Bind.bind, SolanaM.bind,
      ready, beq_self_eq_true, SolanaM.require]
    change (match pubkeyCopy (base + publisherOffset) publisherKey state with
      | .ok () next => SolanaM.bind (pubkeyCopy (base + digestOffset) digest)
          (fun _ => AccountView.writeDataU64 receipt 0 1) next
      | .err code next => .err code next) = .ok () (withDigest.writeU64 base 1)
    rw [copyPublisher]
    simp only [SolanaM.bind, copyDigest]
    simp only [AccountView.writeDataU64, rawStoreU64, UInt64.add_zero, base, AccountView.dataPtr]
  simp only [SolanaM.runEntry, run]
  refine ⟨trivial, SvmState.readU64_writeU64_same _ _ _, ?_, ?_⟩
  · rw [show readPubkey (withDigest.writeU64 base 1) (base + publisherOffset) =
        readPubkey withDigest (base + publisherOffset) by
        simpa using readPubkey_writeU64_field_disj withDigest base publisherOffset 0 1
          (by decide) (by change base.toNat + 8 + 32 ≤ 2 ^ 64; omega)
          (by change base.toNat + 0 + 8 ≤ 2 ^ 64; omega)]
    dsimp only [withDigest]
    rw [readPubkey_writePubkey_disjoint _ _ _ _ digFits pubFits (by
      right; change (base + publisherOffset).toNat + 32 ≤ (base + digestOffset).toNat; omega)]
    exact readPubkey_writePubkey_same _ _ _ pubFits
  · rw [show readPubkey (withDigest.writeU64 base 1) (base + digestOffset) =
        readPubkey withDigest (base + digestOffset) by
        simpa using readPubkey_writeU64_field_disj withDigest base digestOffset 0 1
          (by decide) (by change base.toNat + 40 + 32 ≤ 2 ^ 64; omega)
          (by change base.toNat + 0 + 8 ≤ 2 ^ 64; omega)]
    exact readPubkey_writePubkey_same _ _ _ digFits

theorem receiptSignatureRequired (receipt publisher : AccountView) (state : SvmState)
    (unsigned : state.readU8 (receipt + ABI.accIsSignerOffset) = 0) :
    SolanaM.runEntry (requireSignatures receipt publisher) state =
      (Err.missingRequiredSignature, state) := by
  simp [requireSignatures, AccountView.requireSigner, AccountView.isSigner, rawLoadU8,
    SolanaM.runEntry, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require,
    SolanaM.fail, unsigned]

theorem publisherSignatureRequired (receipt publisher : AccountView) (state : SvmState)
    (receiptSigned : state.readU8 (receipt + ABI.accIsSignerOffset) ≠ 0)
    (unsigned : state.readU8 (publisher + ABI.accIsSignerOffset) = 0) :
    SolanaM.runEntry (requireSignatures receipt publisher) state =
      (Err.missingRequiredSignature, state) := by
  simp [requireSignatures, AccountView.requireSigner, AccountView.isSigner, rawLoadU8,
    SolanaM.runEntry, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require,
    SolanaM.fail, receiptSigned, unsigned]

theorem malformedDigestUnchanged (receipt publisher programId : Ptr) (ix : ByteSlice) (state : SvmState)
    (wrongLength : ix.len ≠ digestSize) :
    SolanaM.runEntry (publish receipt publisher programId ix) state =
      (Err.invalidInstructionData, state) := by
  simp [publish, SolanaM.runEntry, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail, wrongLength]

private theorem publishDispatch (receipt publisher : AccountView) (programId : Ptr)
    (ix : ByteSlice) (state : SvmState) :
    (∃ code, code ≠ 0 ∧ publish receipt publisher programId ix state = .err code state) ∨
      publish receipt publisher programId ix state =
        initializeRecord receipt (AccountView.keyPtr publisher) ix.ptr state := by
  have owner := (pubkeyEq_ok_iff (AccountView.ownerPtr receipt) programId
    (decide (readPubkey state (AccountView.ownerPtr receipt) = readPubkey state programId))
    state state).mpr ⟨rfl, rfl⟩
  simp only [publish, requireSignatures, requireKeyEq, AccountView.requireNonDup,
    AccountView.requireSigner, AccountView.isSigner, AccountView.requireWritable, AccountView.isWritable,
    AccountView.dataLen, Bind.bind, Pure.pure, SolanaM.bind, rawLoadU8, rawLoadU64,
    SolanaM.require, SolanaM.pure]
  by_cases length : (ix.len == digestSize) = true
  case neg => exact Or.inl ⟨Err.invalidInstructionData, by decide, by simp [length, SolanaM.fail]⟩
  simp only [length, ↓reduceIte, SolanaM.pure]
  by_cases receiptFull : (state.readU8 receipt == ABI.nonDupMarker) = true
  case neg => exact Or.inl ⟨Err.invalidAccountData, by decide, by simp [receiptFull, SolanaM.fail]⟩
  simp only [receiptFull, ↓reduceIte, SolanaM.pure]
  by_cases publisherFull : (state.readU8 publisher == ABI.nonDupMarker) = true
  case neg => exact Or.inl ⟨Err.invalidAccountData, by decide, by simp [publisherFull, SolanaM.fail]⟩
  simp only [publisherFull, ↓reduceIte, SolanaM.pure]
  by_cases receiptSigned : (state.readU8 (receipt + ABI.accIsSignerOffset) != 0) = true
  case neg => exact Or.inl ⟨Err.missingRequiredSignature, by decide, by simp [receiptSigned, SolanaM.fail]⟩
  simp only [receiptSigned, ↓reduceIte, SolanaM.pure]
  by_cases publisherSigned : (state.readU8 (publisher + ABI.accIsSignerOffset) != 0) = true
  case neg => exact Or.inl ⟨Err.missingRequiredSignature, by decide, by simp [publisherSigned, SolanaM.fail]⟩
  simp only [publisherSigned, ↓reduceIte, SolanaM.pure]
  by_cases receiptWritable : (state.readU8 (receipt + ABI.accIsWritableOffset) != 0) = true
  case neg => exact Or.inl ⟨Err.invalidAccountData, by decide, by simp [receiptWritable, SolanaM.fail]⟩
  simp only [receiptWritable, ↓reduceIte, SolanaM.pure, owner]
  by_cases ownerMatches : readPubkey state (AccountView.ownerPtr receipt) = readPubkey state programId
  case neg => exact Or.inl ⟨Err.illegalOwner, by decide, by simp [ownerMatches, SolanaM.fail]⟩
  simp only [ownerMatches, decide_true, ↓reduceIte, SolanaM.pure]
  by_cases dataSize : (state.readU64 (receipt + ABI.accDataLenOffset) == recordSize) = true
  · exact Or.inr (by simp [dataSize, SolanaM.pure])
  · exact Or.inl ⟨Err.invalidAccountData, by decide, by simp [dataSize, SolanaM.fail]⟩

/-- Every rejected publication against a sealed account leaves the entire input state unchanged. -/
theorem sealedPublishUnchanged (receipt publisher : AccountView) (programId : Ptr)
    (ix : ByteSlice) (state : SvmState)
    (sealed : state.readU64 (AccountView.dataPtr receipt) ≠ 0) :
    let (code, after) := SolanaM.runEntry (publish receipt publisher programId ix) state
    code ≠ 0 ∧ after = state := by
  rcases publishDispatch receipt publisher programId ix state with ⟨code, nonzero, rejected⟩ | routed
  · simpa [SolanaM.runEntry, rejected] using nonzero
  · have unchanged := sealedRecordUnchanged receipt (AccountView.keyPtr publisher) ix.ptr state sealed
    have run : SolanaM.runEntry (publish receipt publisher programId ix) state =
        SolanaM.runEntry (initializeRecord receipt (AccountView.keyPtr publisher) ix.ptr) state := by
      simp only [SolanaM.runEntry, routed]
    rw [run, unchanged]
    exact ⟨by decide, rfl⟩

/-- With a well-formed input layout, the public instruction's successful result contains
    version 1, the publisher account key, and the exact instruction digest. -/
theorem successfulPublishInstallsFields (receipt publisher : AccountView) (programId : Ptr)
    (ix : ByteSlice) (state result : SvmState)
    (recordFits : (AccountView.dataPtr receipt).toNat + 72 ≤ 2 ^ 64)
    (keyFits : (AccountView.keyPtr publisher).toNat + 32 ≤ 2 ^ 64)
    (digestFits : ix.ptr.toNat + 32 ≤ 2 ^ 64)
    (keyDisjoint : spansDisjoint (AccountView.dataPtr receipt) 72 (AccountView.keyPtr publisher) 32)
    (digestDisjoint : spansDisjoint (AccountView.dataPtr receipt) 72 ix.ptr 32)
    (accepted : SolanaM.runEntry (publish receipt publisher programId ix) state = (0, result)) :
    result.readU64 (AccountView.dataPtr receipt) = 1 ∧
    readPubkey result (AccountView.dataPtr receipt + publisherOffset) =
      readPubkey state (AccountView.keyPtr publisher) ∧
    readPubkey result (AccountView.dataPtr receipt + digestOffset) = readPubkey state ix.ptr := by
  by_cases empty : state.readU64 (AccountView.dataPtr receipt) = 0
  · rcases publishDispatch receipt publisher programId ix state with ⟨_, nonzero, rejected⟩ | routed
    · simp only [SolanaM.runEntry, rejected, Prod.mk.injEq] at accepted
      exact (nonzero accepted.1).elim
    · have seals := sealInstallsPublisherAndDigest receipt (AccountView.keyPtr publisher) ix.ptr state
          empty recordFits keyFits digestFits keyDisjoint digestDisjoint
      have run : SolanaM.runEntry (initializeRecord receipt (AccountView.keyPtr publisher) ix.ptr) state =
          (0, result) := by simpa only [SolanaM.runEntry, routed] using accepted
      rw [run] at seals
      exact seals.2
  · have rejected := sealedPublishUnchanged receipt publisher programId ix state empty
    rw [accepted] at rejected
    exact (rejected.1 rfl).elim

private theorem entrypointDispatch (input : Ptr) (state : SvmState)
    (two : state.readU64 input = 2) :
    ∃ publisher ix programId, entrypoint input state =
      publish (Input.firstAccount input) publisher programId ix state := by
  have cursor (acc : AccountView) : ∃ next, AccountView.nextCursor acc state = .ok next state :=
    ⟨_, (nextCursor_ok_iff acc _ state state).mpr ⟨rfl, rfl⟩⟩
  obtain ⟨publisher, first⟩ := cursor (Input.firstAccount input)
  obtain ⟨after, second⟩ := cursor publisher
  refine ⟨publisher, { ptr := after + 8, len := state.readU64 after },
    after + 8 + state.readU64 after, ?_⟩
  simp [entrypoint, Input.numAccounts, Input.parse2, Input.skipAccounts, rawLoadU64,
    Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure, two, first, second]

/-- The wallet-facing instruction dispatcher rejects every instruction targeting an
    already sealed first account, regardless of its other accounts or instruction bytes. -/
theorem sealedEntrypointUnchanged (input : Ptr) (state : SvmState)
    (sealed : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) ≠ 0) :
    let (code, after) := SolanaM.runEntry (entrypoint input) state
    code ≠ 0 ∧ after = state := by
  by_cases two : state.readU64 input = 2
  · obtain ⟨publisher, ix, programId, routed⟩ := entrypointDispatch input state two
    have run : SolanaM.runEntry (entrypoint input) state =
        SolanaM.runEntry (publish (Input.firstAccount input) publisher programId ix) state := by
      simp only [SolanaM.runEntry, routed]
    rw [run]
    exact sealedPublishUnchanged _ _ _ _ _ sealed
  · simp [entrypoint, Input.numAccounts, rawLoadU64, Bind.bind, SolanaM.bind, SolanaM.require,
      SolanaM.fail, SolanaM.runEntry, two, Err.invalidArgument]

private theorem initializeRecordWritesWithin (receipt publisherKey digest : Ptr)
    (fits : (AccountView.dataPtr receipt).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr receipt) recordSize)
      (initializeRecord receipt publisherKey digest) := by
  let base := AccountView.dataPtr receipt
  change base.toNat + 72 ≤ 2 ^ 64 at fits
  have within (offset width : UInt64) (ending : offset.toNat + width.toNat ≤ 72)
      (positive : 0 < width.toNat) :
      (base + offset).toNat + width.toNat ≤ 2 ^ 64 ∧
        ∀ x, inSpan (base + offset) width x → inSpan base recordSize x := by
    have offsetFits : base.toNat + offset.toNat < 2 ^ 64 := by omega
    have pos := u64_add_toNat_noWrap offsetFits
    refine ⟨by omega, ?_⟩
    intro x inside
    change (base + offset).toNat ≤ x.toNat ∧
      x.toNat < (base + offset).toNat + width.toNat at inside
    change base.toNat ≤ x.toNat ∧ x.toNat < base.toNat + 72
    omega
  have pub := within publisherOffset 32 (by decide) (by decide)
  have hash := within digestOffset 32 (by decide) (by decide)
  have version := within 0 8 (by decide) (by decide)
  unfold initializeRecord
  refine WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 _ _)) fun _ =>
    WritesWithin.seqRight (WritesWithin.require _ _ _) <|
    WritesWithin.seqRight (WritesWithin.weaken pub.2 (WritesWithin.pubkeyCopy _ _ pub.1)) <|
    WritesWithin.seqRight (WritesWithin.weaken hash.2 (WritesWithin.pubkeyCopy _ _ hash.1)) ?_
  simpa [AccountView.writeDataU64, AccountView.dataPtr, base] using
    WritesWithin.weaken version.2 (WritesWithin.rawStoreU64 (base + 0) 1 version.1)

/-- Successful wallet instructions can write only the first account's 72-byte record.
    A receipt in a disjoint account slot is therefore unchanged even when the caller
    seals another receipt in the same instruction. -/
theorem entrypointWritesOnlyReceipt (input : Ptr)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr (Input.firstAccount input)) recordSize) (entrypoint input) := by
  intro state value result accepted
  by_cases two : state.readU64 input = 2
  · obtain ⟨publisher, ix, programId, routed⟩ := entrypointDispatch input state two
    rw [routed] at accepted
    rcases publishDispatch (Input.firstAccount input) publisher programId ix state with
        ⟨_, _, rejected⟩ | publishRouted
    · rw [rejected] at accepted
      cases accepted
    · rw [publishRouted] at accepted
      exact initializeRecordWritesWithin _ _ _ fits _ _ _ accepted
  · simp [entrypoint, Input.numAccounts, rawLoadU64, Bind.bind, SolanaM.bind, SolanaM.require,
      SolanaM.fail, two] at accepted

theorem otherReceiptUnchanged (input : Ptr) (other : AccountView) (state result : SvmState)
    (firstFits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (distinct : spansDisjoint (AccountView.dataPtr (Input.firstAccount input)) 72
      (AccountView.dataPtr other) 72)
    (accepted : entrypoint input state = .ok () result) :
    memEqRange result.mem state.mem (AccountView.dataPtr other) recordSize :=
  (entrypointWritesOnlyReceipt input firstFits).memEqRange_outside accepted
    (fun _ inside => not_inSpan_of_spansDisjoint distinct inside)

end Foundra.ReceiptAnchor
