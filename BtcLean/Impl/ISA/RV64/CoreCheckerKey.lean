import BtcLean.Impl.ISA.RV64.CoreCalling
import BtcLean.Impl.ISA.RV64.CoreGuard
import BtcLean.Impl.ISA.RV64.CoreHeapService
import BtcLean.Impl.ISA.Slices
import BtcLean.Impl.ISA.Spend.KeyShape
import BtcLean.Impl.ISA.X86.CountTests
import BtcLean.Impl.ISA.X86.Slots

/-!
  # The key in the RV64 ECDSA checker

  Checked claims:
  * The prologue saves the caller's registers.
  * A key of a supported shape is copied to the frame. Any other key
    gives the answer zero.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)
open X86 (Slots StackReads.foreign StackReads.foreignTop Counts.same)

set_option maxRecDepth 65536

/-- The entry of CheckECDSASignature. -/
abbrev checkRule : Word := coreRV64CheckECDSASignatureBase

variable {p : Permissions} {m : Memory} {r g : Nat → Word}
  {sp cell back guard vecKey ptr : Word} {key : List UInt8}

/-- The words that the epilogue reads. -/
def checkSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(136, guard), (152, g 23), (160, g 22), (168, g 21), (176, g 20), (184, g 19), (192, g 18),
    (200, g 9), (208, g 8), (216, back)]

/-- The table entry of the stack guard, relative to the function. -/
private theorem checkGuard : coreRV64CheckECDSASignatureBase + 7024686#64 = guardSlot := by
  decide

/-- The prologue and the comparison with the empty range. -/
theorem checkerEnter (linked : Linked p m) (room : Room p 61440 224 0 sp)
    (top : r 2 = sp + 224#64) (kept : ∀ j ∈ saved, r j = g j) (link : r 1 = back)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 61440) (61440 + 224) cell guard)
    (keyArg : r 12 = vecKey) (access : Span p.readable vecKey 16) (even : vecKey.toNat % 8 = 0)
    (first : readLE m vecKey 8 = ptr) (last : readLE m (vecKey + 8#64) 8 = ptr + word key.length)
    (small : key.length < 2 ^ 31) :
    CheckedArrives p ⟨checkRule + 0, r, m⟩ (fun t =>
      t.pc = checkRule + (if key = [] then 106 else 48) ∧ t.regs 2 = sp ∧ t.regs 16 = ptr ∧
      t.regs 17 = ptr + word key.length ∧ t.regs 20 = cell ∧
      (∀ j ∈ [3, 4, 10, 11, 13, 14, 24, 25, 26, 27], t.regs j = r j) ∧
      Changes (spots sp [(136, 8), (152, 72)]) m t.mem ∧
      Slots t.mem sp (checkSaved g guard back)) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  rw [saved_all] at kept
  have s1 := seen.slotRead
  have s2 := seen.read
  have a0 := first_access access even 8 (by decide) (by decide)
  have a8 := field_access access even 8#64 8 (by decide) (by decide)
  have test : (ptr == ptr + word key.length) = decide (key = []) := by
    by_cases empty : key = []
    · subst empty
      simp [word]
    · rw [BEq.comm (a := ptr), X86.Counts.differ ptr (List.length_pos_iff.mpr empty) (by omega)]
      simp [empty]
  by_cases empty : key = []
  · rw [decide_eq_true empty] at test
    rw [ite_eq_left empty]
    rv_steps 11 linked ex room [top, keyArg, first, last, test, checkGuard, seen.slot, seen.value,
      link, StackReads.foreign seen.slotGap, StackReads.foreign seen.gap] 106
    refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, by simp [put_apply], by rv_spots, ?_⟩
    simp only [Slots, checkSaved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> rv_norm [kept]
  · rw [decide_eq_false empty] at test
    rw [ite_eq_right empty]
    rv_steps 11 linked ex room [top, keyArg, first, last, test, checkGuard, seen.slot, seen.value,
      link, StackReads.foreign seen.slotGap, StackReads.foreign seen.gap] 48
    refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, by simp [put_apply], by rv_spots, ?_⟩
    simp only [Slots, checkSaved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> rv_norm [kept]

/-- The registers that stay fixed between the key copy and the epilogue. -/
def checkFixed (g : Nat → Word) (sp checker version script cell : Word) : Nat → Word
  | 2 => sp
  | 8 => checker
  | 18 => version
  | 19 => script
  | 20 => cell
  | 22 => sp + 64#64
  | j => g j

/-- Each of these registers holds its fixed value. -/
def CheckHold (g : Nat → Word) (sp checker version script cell : Word) (r : Nat → Word) : Prop :=
  ∀ j ∈ [2, 3, 4, 8, 18, 19, 20, 22, 24, 25, 26, 27],
    r j = checkFixed g sp checker version script cell j

/-- The range test for two adjacent tags. -/
private theorem pairTest (tag : UInt8) :
    decide (BitVec.toNat (BitVec.signExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 tag.toBitVec + 18446744073709551614#64)) &&& 255#64) ≤ 1) =
      decide (tag = 2 ∨ tag = 3) := by
  have all : ∀ i : Fin 256, decide (BitVec.toNat (BitVec.signExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (⟨⟨i⟩⟩ : UInt8).toBitVec + 18446744073709551614#64)) &&& 255#64) ≤ 1) =
      decide ((⟨⟨i⟩⟩ : UInt8) = 2 ∨ (⟨⟨i⟩⟩ : UInt8) = 3) := by decide +kernel
  exact all tag.toBitVec.toFin

/-- The range test for the two hybrid tags. -/
theorem hybridTest (tag : UInt8) :
    decide (1 < BitVec.toNat (BitVec.signExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 tag.toBitVec + 18446744073709551610#64)) &&& 255#64)) =
      !decide (tag = 6 ∨ tag = 7) := by
  have all : ∀ i : Fin 256, decide (1 < BitVec.toNat (BitVec.signExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (⟨⟨i⟩⟩ : UInt8).toBitVec + 18446744073709551610#64)) &&& 255#64)) =
      !decide ((⟨⟨i⟩⟩ : UInt8) = 6 ∨ (⟨⟨i⟩⟩ : UInt8) = 7) := by decide +kernel
  exact all tag.toBitVec.toFin

private theorem fullTest (tag : UInt8) :
    (BitVec.zeroExtend 64 tag.toBitVec == 4#64) = decide (tag = 4) := by
  have all : ∀ i : Fin 256, (BitVec.zeroExtend 64 (⟨⟨i⟩⟩ : UInt8).toBitVec == 4#64) =
      decide ((⟨⟨i⟩⟩ : UInt8) = 4) := by decide +kernel
  exact all tag.toBitVec.toFin

/-- A key of the right shape is copied to the frame. Any other key gives
the answer zero. -/
theorem checkerKey (linked : Linked p m) (some : key ≠ []) (top : r 2 = sp)
    (first : r 16 = ptr) (last : r 17 = ptr + word key.length) (hold : r 20 = cell)
    (small : key.length < 2 ^ 30) (read : Span p.readable ptr key.length)
    (data : ShaReply.argument m ptr (word key.length) = key)
    (kept : ∀ j ∈ [3, 4, 24, 25, 26, 27], r j = g j) :
    CheckedArrives p ⟨checkRule + 48, r, m⟩ (fun t => t.mem = m ∧
      ((¬Spend.HasKeyShape key ∧ t.pc = checkRule + 108 ∧ t.regs 8 = 0 ∧ t.regs 2 = sp ∧
          t.regs 20 = cell ∧ ∀ j ∈ [3, 4, 24, 25, 26, 27], t.regs j = g j) ∨
        (Spend.HasKeyShape key ∧ t.pc = HeapService.copy.base ∧ t.regs 1 = checkRule + 162 ∧
          CheckHold g sp (r 10) (r 14) (r 13) cell t.regs ∧ t.regs 9 = r 11 ∧
          t.regs 10 = sp + 64#64 ∧ t.regs 11 = ptr ∧ t.regs 12 = word key.length))) := by
  obtain ⟨tag, rest, rfl⟩ := List.exists_cons_of_ne_nil some
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  have byte : readLE m ptr 1 = tag.toBitVec.zeroExtend 64 := by
    have := slice_byte (i := 0) data (by simp)
    rw [Btcd.RiscV.readByte]
    rw [show ptr + BitVec.ofNat 64 0 = ptr from BitVec.add_zero ptr] at this
    rw [this]
    rfl
  have access : DataAccess p.readable ptr 1 := ⟨Nat.mod_one _, span_head read (by simp)⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    at kept
  generalize size : (tag :: rest).length = n at *
  have span : ptr + word n - ptr = word n := X86.Counts.span ptr n
  have t33 : (33#64 == word n) = decide (33 = n) := X86.Counts.same (n := 33) (by decide) (by omega)
  have t65 : (65#64 == word n) = decide (65 = n) := X86.Counts.same (n := 65) (by decide) (by omega)
  have pairT := pairTest tag
  have hybridT := hybridTest tag
  have fullT := fullTest tag
  have shape : Spend.HasKeyShape (tag :: rest) ↔ n = Spend.keySize tag := by
    rw [Spend.HasKeyShape, size]
  rw [shape, Spend.keySize]
  by_cases two : tag = 2 ∨ tag = 3
  · rw [ite_eq_left two]
    rw [decide_eq_true two] at pairT
    by_cases fit : 33 = n
    · rw [decide_eq_true fit] at t33
      rv_steps 4 linked ex linked [top, first, last, hold, byte, span, t33, pairT]
      refine ⟨_, .refl, rfl, .inr ⟨fit.symm, by dsimp only; decide, rfl, ?_, rfl, rfl, rfl, ?_⟩⟩
      · simp [CheckHold, checkFixed, put_apply, kept, top, hold]
      · exact congrArg word fit
    · rw [decide_eq_false fit] at t33
      rv_steps 4 linked ex linked [top, first, last, hold, byte, span, t33, pairT] 108
      exact ⟨_, .refl, rfl, .inl ⟨fun eq => fit eq.symm, rfl, rfl, top, hold,
        by simp [put_apply, kept]⟩⟩
  rw [ite_eq_right two]
  rw [decide_eq_false two] at pairT
  by_cases four : tag = 4
  · rw [ite_eq_left (.inl four)]
    rw [decide_eq_true four] at fullT
    by_cases fit : 65 = n
    · rw [decide_eq_true fit] at t65
      rv_steps 4 linked ex linked [top, first, last, hold, byte, span, t65, pairT, fullT]
      refine ⟨_, .refl, rfl, .inr ⟨fit.symm, by dsimp only; decide, rfl, ?_, rfl, rfl, rfl, ?_⟩⟩
      · simp [CheckHold, checkFixed, put_apply, kept, top, hold]
      · exact congrArg word fit
    · rw [decide_eq_false fit] at t65
      rv_steps 4 linked ex linked [top, first, last, hold, byte, span, t65, pairT, fullT] 108
      exact ⟨_, .refl, rfl, .inl ⟨fun eq => fit eq.symm, rfl, rfl, top, hold,
        by simp [put_apply, kept]⟩⟩
  rw [decide_eq_false four] at fullT
  by_cases six : tag = 6 ∨ tag = 7
  · rw [ite_eq_left (.inr six)]
    rw [decide_eq_true six] at hybridT
    by_cases fit : 65 = n
    · rw [decide_eq_true fit] at t65
      rv_steps 5 linked ex linked [top, first, last, hold, byte, span, t65, pairT, fullT, hybridT]
      refine ⟨_, .refl, rfl, .inr ⟨fit.symm, by dsimp only; decide, rfl, ?_, rfl, rfl, rfl, ?_⟩⟩
      · simp [CheckHold, checkFixed, put_apply, kept, top, hold]
      · exact congrArg word fit
    · rw [decide_eq_false fit] at t65
      rv_steps 5 linked ex linked [top, first, last, hold, byte, span, t65, pairT, fullT,
        hybridT] 108
      exact ⟨_, .refl, rfl, .inl ⟨fun eq => fit eq.symm, rfl, rfl, top, hold,
        by simp [put_apply, kept]⟩⟩
  · rw [ite_eq_right fun h => h.elim four six]
    rw [decide_eq_false six] at hybridT
    rv_steps 4 linked ex linked [top, first, last, hold, byte, pairT, fullT, hybridT] 108
    exact ⟨_, .refl, rfl, .inl ⟨fun eq => by subst eq; simp at size, rfl, rfl, top, hold,
      by simp [put_apply, kept]⟩⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
