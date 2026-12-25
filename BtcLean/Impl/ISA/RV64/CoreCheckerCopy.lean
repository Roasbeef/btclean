import BtcLean.Impl.ISA.RV64.CoreCheckerKey

/-!
  # The signature copy in the RV64 ECDSA checker

  Checked claims:
  * An empty signature gives the answer zero.
  * Any other signature is copied to a new block. The first two pointers
    of the vector address its start.
  * The last byte leaves the vector.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)
open X86 (StackReads.foreign StackReads.foreignTop Counts.same)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word}
  {sp cell vecSig ptr checker version script a : Word} {sig : List UInt8} {tag : UInt8} {n : Nat}

/-- The tests of the copied first byte. -/
private theorem firstTest (tag : UInt8) :
    decide (BitVec.toNat (BitVec.signExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 tag.toBitVec + 18446744073709551614#64)) &&& 255#64) ≤ 2) =
      decide (tag = 2 ∨ tag = 3 ∨ tag = 4) := by
  have all : ∀ i : Fin 256, decide (BitVec.toNat (BitVec.signExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (⟨⟨i⟩⟩ : UInt8).toBitVec + 18446744073709551614#64)) &&& 255#64) ≤ 2) =
      decide ((⟨⟨i⟩⟩ : UInt8) = 2 ∨ (⟨⟨i⟩⟩ : UInt8) = 3 ∨ (⟨⟨i⟩⟩ : UInt8) = 4) := by
    decide +kernel
  exact all tag.toBitVec.toFin

/-- The copied byte passes the second test. -/
theorem checkerAgain (linked : Linked p m) (room : Room p 61440 224 0 sp) (top : r 2 = sp)
    (byte : readLE m (sp + 64#64) 1 = tag.toBitVec.zeroExtend 64)
    (good : tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 6 ∨ tag = 7) :
    CheckedArrives p ⟨checkRule + 162, r, m⟩ (fun t => t.pc = checkRule + 192 ∧ t.mem = m ∧
      ∀ j ∈ 2 :: saved, t.regs j = r j) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  have one := firstTest tag
  by_cases low : tag = 2 ∨ tag = 3 ∨ tag = 4
  · rw [decide_eq_true low] at one
    rv_steps 1 linked ex room [top, byte, one] 192
    exact ⟨_, .refl, rfl, rfl, by simp [saved, put_apply]⟩
  · rw [decide_eq_false low] at one
    have two := hybridTest tag
    rw [decide_eq_true (show tag = 6 ∨ tag = 7 by tauto)] at two
    rv_steps 2 linked ex room [top, byte, one, two] 192
    exact ⟨_, .refl, rfl, rfl, by simp [saved, put_apply]⟩

/-- The size of the signature is measured and requested. -/
theorem checkerMeasure (linked : Linked p m) (room : Room p 61440 224 0 sp) (top : r 2 = sp)
    (vec : r 9 = vecSig) (access : Span p.readable vecSig 16) (even : vecSig.toNat % 8 = 0)
    (first : readLE m vecSig 8 = ptr) (last : readLE m (vecSig + 8#64) 8 = ptr + word sig.length)
    (small : sig.length < 2 ^ 30) :
    CheckedArrives p ⟨checkRule + 192, r, m⟩ (fun t => Changes (spots sp [(8, 24)]) m t.mem ∧
      (∀ j ∈ [2, 3, 4, 9, 18, 19, 20, 22, 24, 25, 26, 27], t.regs j = r j) ∧
      if sig = [] then t.pc = checkRule + 108 ∧ t.regs 8 = 0
      else t.pc = HeapService.new.base ∧ t.regs 1 = checkRule + 224 ∧ t.regs 8 = r 8 ∧
        t.regs 10 = word sig.length ∧ t.regs 21 = word sig.length) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  have a0 := first_access access even 8 (by decide) (by decide)
  have a8 := field_access access even 8#64 8 (by decide) (by decide)
  have span : ptr + word sig.length - ptr = word sig.length := X86.Counts.span ptr _
  by_cases empty : sig = []
  · subst empty
    have same : ptr + word ([] : List UInt8).length = ptr := BitVec.add_zero ptr
    rw [same] at last span
    rv_steps 9 linked ex room [top, vec, first, last, span, beq_self_eq_true] 108
    exact ⟨_, .refl, by rv_spots, by simp [put_apply], rfl, rfl⟩
  · have test := X86.Counts.differ ptr (List.length_pos_iff.mpr empty) (by omega)
    have plus : decide ((word sig.length).toInt < (0#64 : Word).toInt) = false := by
      rw [BitVec.toInt_eq_toNat_of_lt (by rw [X86.Counts.value (by omega)]; omega)]
      exact decide_eq_false (by rw [show (0#64 : Word).toInt = 0 from rfl]; omega)
    rv_steps 6 linked ex room [top, vec, first, last, span, test, plus]
    refine ⟨_, .refl, by rv_spots, by simp [put_apply], ?_⟩
    rw [ite_eq_right empty]
    exact ⟨by dsimp only; decide, rfl, rfl, rfl, rfl⟩

/-- The new block gets the copy. -/
theorem checkerPlace (linked : Linked p m) (room : Room p 61440 224 0 sp) (top : r 2 = sp)
    (vec : r 9 = vecSig) (access : Span p.readable vecSig 16) (even : vecSig.toNat % 8 = 0)
    (gap : DisjointRead (sp - BitVec.ofNat 64 61440) (61440 + 224) vecSig 16)
    (first : readLE m vecSig 8 = ptr) (last : readLE m (vecSig + 8#64) 8 = ptr + word sig.length)
    (size : r 21 = word sig.length) (some : 0 < sig.length) (small : sig.length < 2 ^ 30)
    (block : r 10 = a) (write : Span p.writable a 1) (read : Span p.readable ptr 1) :
    CheckedArrives p ⟨checkRule + 224, r, m⟩ (fun t => ∃ heap,
      Changes (spots sp [(8, 24)]) m heap ∧ readLE heap (sp + 8#64) 8 = a ∧
      readLE heap (sp + 24#64) 8 = a + word sig.length ∧
      (∀ j ∈ [2, 3, 4, 8, 18, 19, 20, 22, 24, 25, 26, 27], t.regs j = r j) ∧
      t.regs 9 = a ∧ t.regs 23 = a + word sig.length ∧
      if sig.length = 1 then t.pc = checkRule + 472 ∧ t.mem = storeLE 1 heap a (readLE heap ptr 1)
      else t.pc = HeapService.move.base ∧ t.regs 1 = checkRule + 260 ∧ t.mem = heap ∧
        t.regs 10 = a ∧ t.regs 11 = ptr ∧ t.regs 12 = word sig.length) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  have a0 := first_access access even 8 (by decide) (by decide)
  have a8 := field_access access even 8#64 8 (by decide) (by decide)
  have g8 := gap.field 8 8 (by decide)
  have g0 : DisjointRead (sp - BitVec.ofNat 64 61440) (61440 + 224) vecSig 8 :=
    fun i lt => gap i (by omega)
  have span : ptr + word sig.length - ptr = word sig.length := X86.Counts.span ptr _
  have value : (word sig.length).toNat = sig.length := X86.Counts.value (by omega)
  have cond : decide ((word sig.length).toInt ≤ (1#64 : Word).toInt) = decide (sig.length = 1) := by
    have : (1#64 : Word).toInt = 1 := by decide
    rw [this, BitVec.toInt_eq_toNat_of_lt (by omega), value]
    exact decide_eq_decide.mpr (by omega)
  by_cases one : sig.length = 1
  · rw [decide_eq_true one] at cond
    have single : (word sig.length != 1#64) = false := by rw [one]; rfl
    rv_steps 5 linked ex room [top, vec, first, last, span, size, block, cond, single,
      StackReads.foreign g8, StackReads.foreign g0]
    rv_steps 1 linked ex room [top, block, single]
    refine ⟨⟨Nat.mod_one _, read⟩, ⟨Nat.mod_one _, write⟩, ?_⟩
    refine ⟨_, .refl, storeLE 8 (storeLE 8 (storeLE 8 m (sp + 24#64) (a + word sig.length))
      (sp + 8#64) a) (sp + 16#64) a, ?_, ?_, ?_, by simp [put_apply], rfl, rfl, ?_⟩
    rotate_left 3
    · rw [ite_eq_left one]
      exact ⟨rfl, rfl⟩
    · repeat first
        | with_reducible exact Changes.refl
        | with_reducible refine X86.StackReads.spot ?_ _ (by decide)
    · simp (disch := decide) only [X86.StackReads.skip, X86.StackReads.eight]
    · simp (disch := decide) only [X86.StackReads.skip, X86.StackReads.eight]
  · rw [decide_eq_false one] at cond
    rv_steps 5 linked ex room [top, vec, first, last, span, size, block, cond,
      StackReads.foreign g8, StackReads.foreign g0]
    refine ⟨_, .refl, storeLE 8 (storeLE 8 (storeLE 8 m (sp + 24#64) (a + word sig.length))
      (sp + 8#64) a) (sp + 16#64) a, ?_, ?_, ?_, by simp [put_apply], rfl, rfl, ?_⟩
    rotate_left 3
    · rw [ite_eq_right one]
      exact ⟨by dsimp only; decide, rfl, rfl, block, rfl, rfl⟩
    · repeat first
        | with_reducible exact Changes.refl
        | with_reducible refine X86.StackReads.spot ?_ _ (by decide)
    · simp (disch := decide) only [X86.StackReads.skip, X86.StackReads.eight]
    · simp (disch := decide) only [X86.StackReads.skip, X86.StackReads.eight]

/-- The path for one byte joins the other path. -/
theorem checkerJoin (linked : Linked p m) :
    CheckedArrives p ⟨checkRule + 472, r, m⟩ (fun t => t.pc = checkRule + 260 ∧ t.mem = m ∧
      ∀ j ∈ 2 :: saved, t.regs j = r j) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  rv_steps 1 linked ex linked [] 260
  exact ⟨_, .refl, rfl, rfl, by simp [saved, put_apply]⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
