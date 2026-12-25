import BtcLean.Impl.ISA.RV64.CoreCalling
import BtcLean.Impl.ISA.RV64.CoreGuard
import BtcLean.Impl.ISA.RV64.CoreKeySession
import BtcLean.Impl.ISA.X86.CheckSigVerifyBlocks

/-!
  # The code of the RV64 CPubKey::Verify

  The function keeps the parsed key and the parsed pair in a frame of
  192 bytes.

  Checked claims:
  * The first byte of the key selects a length of 33 or 65 bytes.
  * Each block reaches the next call with the documented arguments.
  * The epilogue restores the caller's registers.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open CoreSha (saved)
open StackBlock (spots)
open X86 (Slots StackReads.foreign)
open X86.CheckSig (KeyTag)

set_option maxRecDepth 65536

/-- The entry of CPubKey::Verify. -/
abbrev verifyRule : Word := coreRV64PubKeyVerifyBase

variable {p : Permissions} {m : Memory} {r g : Nat → Word}
  {sp cell back guard key data len : Word}

/-- The words that the epilogue reads. -/
def verifySaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(136, guard), (144, g 20), (152, g 19), (160, g 18), (168, g 9), (176, g 8), (184, back)]

/-- The registers of the function: the signature object, the guard, the
digest, the pointer to the context and the parsed key. -/
def verifyHeld (g : Nat → Word) (sp sig digest cell : Word) : Nat → Word
  | 8 => sig
  | 9 => cell
  | 18 => digest
  | 19 => coreRV64SecpContextSlotBase
  | 20 => sp + 8#64
  | j => g j

/-- The table entry of the stack guard, relative to the function. -/
private theorem verifyGuard : coreRV64PubKeyVerifyBase + 7069334#64 = guardSlot := by
  decide

/-- The table entry of the pointer to the context, relative to the function. -/
private theorem verifyEntry : coreRV64PubKeyVerifyBase + 7079414#64 = contextEntry := by
  decide

/-- The prologue and the call of the key parser. -/
theorem verifyEnter (linked : Linked p m) (room : Room p 50176 192 0 sp)
    (top : r 2 = sp + 192#64) (kept : ∀ j ∈ saved, r j = g j) (link : r 1 = back)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 50176) (50176 + 192) cell guard)
    (secp : SecpMapped p m)
    (entryGap : DisjointRead (sp - BitVec.ofNat 64 50176) (50176 + 192) contextEntry 8)
    (slotGap : DisjointRead (sp - BitVec.ofNat 64 50176) (50176 + 192)
      coreRV64SecpContextSlotBase 8)
    (read : DataAccess p.readable (r 10) 1)
    (away : DisjointRead (sp - BitVec.ofNat 64 50176) (50176 + 192) (r 10) 1)
    (tag : KeyTag (readLE m (r 10) 1) len) :
    CheckedArrives p ⟨verifyRule + 0, r, m⟩ (fun t => ∃ low,
      Calling sp (verifyHeld g sp (r 12) (r 11) cell) low coreRV64SecpPubKeyParseBase
        (verifyRule + 124) t ∧
      t.regs 10 = coreRV64SecpContextBase ∧ t.regs 11 = sp + 8#64 ∧ t.regs 12 = r 10 ∧
      t.regs 13 = len ∧ Changes (spots sp [(136, 56)]) m low ∧
      Slots low sp (verifySaved g guard back)) := by
  have ex := (linked .keyVerify).2
  replace linked := (linked .keyVerify).1
  simp only [Code.base, Code.image] at linked ex
  rw [saved_all] at kept
  have s1 := seen.slotRead
  have s2 := seen.read
  have s3 := secp.entryRead
  have s4 := secp.slotRead
  generalize byte : readLE m (r 10) 1 = x at tag
  obtain ⟨change, slots⟩ : Changes (spots sp [(136, 56)]) m
      (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 176#64)
        (r 8)) (sp + 168#64) (r 9)) (sp + 160#64) (r 18)) (sp + 184#64) back) (sp + 152#64) (r 19))
          (sp + 144#64) (r 20)) (sp + 136#64) guard) ∧
      Slots (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp +
        176#64) (r 8)) (sp + 168#64) (r 9)) (sp + 160#64) (r 18)) (sp + 184#64) back) (sp + 152#64)
          (r 19)) (sp + 144#64) (r 20)) (sp + 136#64) guard) sp
        (verifySaved g guard back) := by
    refine ⟨?_, ?_⟩
    · repeat first
        | with_reducible exact Changes.refl
        | with_reducible refine X86.StackReads.spot ?_ _ (by decide)
    simp only [Slots, verifySaved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> rv_norm [kept]
  have keep (q : Nat → Word) (h8 : q 8 = r 12) (h9 : q 9 = cell) (h18 : q 18 = r 11)
      (h19 : q 19 = coreRV64SecpContextSlotBase) (h20 : q 20 = sp + 8#64)
      (rest : ∀ j ∈ [3, 4, 21, 22, 23, 24, 25, 26, 27], q j = r j) :
      ∀ j ∈ saved, q j = verifyHeld g sp (r 12) (r 11) cell j := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      at rest
    simp [saved, verifyHeld, h8, h9, h18, h19, h20, rest, kept]
  rcases tag with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rv_steps 10 linked ex room [top, verifyGuard, verifyEntry, seen.slot, seen.value, link, byte,
      secp.entry, secp.slot, StackReads.foreign seen.slotGap, StackReads.foreign seen.gap,
      StackReads.foreign away, StackReads.foreign entryGap, StackReads.foreign slotGap]
    exact ⟨_, .refl, _, ⟨by dsimp only; decide, rfl, rfl, rfl,
      keep _ rfl rfl rfl rfl rfl (by simp [put_apply])⟩, rfl, rfl,
      rfl, rfl, change, slots⟩
  · rv_steps 10 linked ex room [top, verifyGuard, verifyEntry, seen.slot, seen.value, link, byte,
      secp.entry, secp.slot, StackReads.foreign seen.slotGap, StackReads.foreign seen.gap,
      StackReads.foreign away, StackReads.foreign entryGap, StackReads.foreign slotGap]
    exact ⟨_, .refl, _, ⟨by dsimp only; decide, rfl, rfl, rfl,
      keep _ rfl rfl rfl rfl rfl (by simp [put_apply])⟩, rfl, rfl,
      rfl, rfl, change, slots⟩
  · rv_steps 10 linked ex room [top, verifyGuard, verifyEntry, seen.slot, seen.value, link, byte,
      secp.entry, secp.slot, StackReads.foreign seen.slotGap, StackReads.foreign seen.gap,
      StackReads.foreign away, StackReads.foreign entryGap, StackReads.foreign slotGap]
    exact ⟨_, .refl, _, ⟨by dsimp only; decide, rfl, rfl, rfl,
      keep _ rfl rfl rfl rfl rfl (by simp [put_apply])⟩, rfl, rfl,
      rfl, rfl, change, slots⟩
  · rv_steps 11 linked ex room [top, verifyGuard, verifyEntry, seen.slot, seen.value, link, byte,
      secp.entry, secp.slot, StackReads.foreign seen.slotGap, StackReads.foreign seen.gap,
      StackReads.foreign away, StackReads.foreign entryGap, StackReads.foreign slotGap]
    exact ⟨_, .refl, _, ⟨by dsimp only; decide, rfl, rfl, rfl,
      keep _ rfl rfl rfl rfl rfl (by simp [put_apply])⟩, rfl, rfl,
      rfl, rfl, change, slots⟩
  · rv_steps 11 linked ex room [top, verifyGuard, verifyEntry, seen.slot, seen.value, link, byte,
      secp.entry, secp.slot, StackReads.foreign seen.slotGap, StackReads.foreign seen.gap,
      StackReads.foreign away, StackReads.foreign entryGap, StackReads.foreign slotGap]
    exact ⟨_, .refl, _, ⟨by dsimp only; decide, rfl, rfl, rfl,
      keep _ rfl rfl rfl rfl rfl (by simp [put_apply])⟩, rfl, rfl,
      rfl, rfl, change, slots⟩

/-- The function returns the bit in A0. -/
theorem verifyLeave (linked : Linked p m) (room : Room p 50176 192 0 sp) (top : r 2 = sp)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 50176) (50176 + 192) cell guard)
    (hold : r 9 = cell)
    (saves : Slots m sp (verifySaved g guard back)) (even : back.toNat % 2 = 0)
    (kept : ∀ j ∈ [3, 4, 21, 22, 23, 24, 25, 26, 27], r j = g j) :
    CheckedArrives p ⟨verifyRule + 70, r, m⟩ (fun t => CallSite (sp + 192#64) g back t ∧
      t.mem = m ∧ t.regs 10 = r 10) := by
  have ex := (linked .keyVerify).2
  replace linked := (linked .keyVerify).1
  simp only [Code.base, Code.image] at linked ex
  have s2 := seen.read
  simp only [Slots, verifySaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at saves
  obtain ⟨s136, s144, s152, s160, s168, s176, s184, -⟩ := saves
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    at kept
  rv_steps 2 linked ex room [top, hold, seen.value, s136, s144, s152, s160, s168, s176, s184,
    bne_self_eq_false]
  exact ⟨_, .refl, ⟨even_link even, rfl, by simp [saved, put_apply, kept]⟩, rfl, rfl⟩

/-- A failed parser gives zero. -/
theorem verifyBad {site : Word} (linked : Linked p m)
    (path : site = verifyRule + 124 ∨ site = verifyRule + 140) (bad : r 10 = 0) :
    CheckedArrives p ⟨site, r, m⟩ (fun t => t.pc = verifyRule + 70 ∧ t.mem = m ∧
      (∀ j ∈ 2 :: saved, t.regs j = r j) ∧ t.regs 10 = 0) := by
  have ex := (linked .keyVerify).2
  replace linked := (linked .keyVerify).1
  simp only [Code.base, Code.image] at linked ex
  rcases path with rfl | rfl <;>
  · rv_steps 2 linked ex linked [bad, beq_self_eq_true] 70
    exact ⟨_, .refl, rfl, rfl, by simp [saved, put_apply], rfl⟩

/-- The key is good. The signature is parsed next. -/
theorem verifyKey (linked : Linked p m) (good : r 10 = 1) (top : r 2 = sp)
    (first : readLE m (r 8) 8 = data) (last : readLE m (r 8 + 8#64) 8 = data + len)
    (one : DataAccess p.readable (r 8) 8) (two : DataAccess p.readable (r 8 + 8#64) 8) :
    CheckedArrives p ⟨verifyRule + 124, r, m⟩ (fun t =>
      Calling sp (fun j => if j = 8 then sp + 72#64 else r j) m coreRV64ParseDerLaxBase
        (verifyRule + 140) t ∧
      t.regs 10 = sp + 72#64 ∧ t.regs 11 = data ∧ t.regs 12 = len) := by
  have ex := (linked .keyVerify).2
  replace linked := (linked .keyVerify).1
  simp only [Code.base, Code.image] at linked ex
  have cut : data + len - data = len := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rv_steps 2 linked ex linked [good, top, first, last, cut,
    show (1#64 == 0#64) = false from by decide]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, top, by simp [saved, put_apply]⟩, rfl, rfl,
    rfl⟩

/-- The pair is good. It is normalized next. -/
theorem verifyNormalize (linked : Linked p m) (good : r 10 = 1) (top : r 2 = sp)
    (pair : r 8 = sp + 72#64) (slotAt : r 19 = coreRV64SecpContextSlotBase)
    (secp : SecpMapped p m) :
    CheckedArrives p ⟨verifyRule + 140, r, m⟩ (fun t =>
      Calling sp r m coreRV64SecpSignatureNormalizeBase (verifyRule + 154) t ∧
      t.regs 10 = coreRV64SecpContextBase ∧ t.regs 11 = sp + 72#64 ∧
      t.regs 12 = sp + 72#64) := by
  have ex := (linked .keyVerify).2
  replace linked := (linked .keyVerify).1
  simp only [Code.base, Code.image] at linked ex
  have s4 := secp.slotRead
  rv_steps 2 linked ex linked [good, pair, slotAt, secp.slot,
    show (1#64 == 0#64) = false from by decide]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, top, by simp [saved, put_apply]⟩, rfl, rfl,
    rfl⟩

/-- The last call checks the pair against the digest and the key. -/
theorem verifyPair (linked : Linked p m) (top : r 2 = sp) (pair : r 8 = sp + 72#64)
    (keyAt : r 20 = sp + 8#64) (slotAt : r 19 = coreRV64SecpContextSlotBase)
    (secp : SecpMapped p m) :
    CheckedArrives p ⟨verifyRule + 154, r, m⟩ (fun t =>
      Calling sp r m coreRV64SecpVerifyBase (verifyRule + 168) t ∧
      t.regs 10 = coreRV64SecpContextBase ∧ t.regs 11 = sp + 72#64 ∧ t.regs 12 = r 18 ∧
      t.regs 13 = sp + 8#64) := by
  have ex := (linked .keyVerify).2
  replace linked := (linked .keyVerify).1
  simp only [Code.base, Code.image] at linked ex
  have s4 := secp.slotRead
  rv_steps 1 linked ex linked [pair, slotAt, keyAt, secp.slot]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, top, by simp [saved, put_apply]⟩, rfl, rfl,
    rfl, rfl⟩

/-- The status becomes a bit. -/
theorem verifyBit {ok : Bool} (linked : Linked p m) (status : r 10 = if ok then 1 else 0) :
    CheckedArrives p ⟨verifyRule + 168, r, m⟩ (fun t => t.pc = verifyRule + 70 ∧ t.mem = m ∧
      (∀ j ∈ 2 :: saved, t.regs j = r j) ∧ t.regs 10 = if ok then 1 else 0) := by
  have ex := (linked .keyVerify).2
  replace linked := (linked .keyVerify).1
  simp only [Code.base, Code.image] at linked ex
  rv_steps 1 linked ex linked [status] 70
  exact ⟨_, .refl, rfl, rfl, by simp [saved, put_apply], by cases ok <;> rfl⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
