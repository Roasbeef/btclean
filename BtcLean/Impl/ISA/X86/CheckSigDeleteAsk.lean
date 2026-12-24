import BtcLean.Impl.ISA.X86.CheckSigDeleteSkip
import BtcLean.Impl.ISA.X86.CheckSigReader

/-!
  # Reading the next opcode of the scan on x86-64

  Behind the skipped copies the scan calls GetScriptOp. Its answer
  decides whether the scan goes on or the rest is copied.

  Checked claims:
  * The call passes the iterator, the opcode slot and the script's end.
  * The answer selects the insertion for the current storage form.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs script ptr cur : Word} {cap size : Nat} {code : List UInt8}

/-- The call of GetScriptOp. -/
theorem deleteAsk (linked : Linked p m) (room : StackRoom p 4112 192 0 sp) (top : r 4 = sp)
    (ref : readLE m (sp + 16#64) 8 = script) (access : UserSpan p.readable script 32)
    (source : HeapScript m script ptr cap code) :
    CheckedArrives p ⟨delete + 377, r, f, m, fs⟩ (fun t =>
      Calling sp fs t.regs m coreAMD64GetOpBase (delete + 425) t ∧ t.regs 7 = sp + 72#64 ∧
      t.regs 2 = sp + 68#64 ∧ t.regs 1 = 0 ∧ t.regs 6 = ptr + word code.length ∧
      ∀ j ∈ calleeSaved, t.regs j = r j) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have a28 : UserSpan p.readable (script + 28#64) 4 := access.field 28 4 (by decide)
  have a0 : UserSpan p.readable script 8 := by simpa using access.field 0 8 (by decide)
  have short := source.short
  have low := Counts.low (n := code.length) (by omega)
  have none : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide
  rcases source.form with ⟨short, rfl, rfl, field⟩ | ⟨-, block⟩
  · have value := Counts.value (n := code.length) (by omega)
    have direct := Counts.inline (n := code.length) (by omega)
    x86_walk linked ex room [top, ref, field, low, none, value, direct, short, Counts.low28,
      decide_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [linkSlot_eq], ?_,
      fun _ _ => rfl⟩, ?_, ?_, ?_, ?_, by simp [calleeSaved, put_apply]⟩
    · rw [linkSlot_eq]; rfl
    all_goals simp [put_apply]
  · obtain ⟨field, base, -, -, -⟩ := block
    have low29 := Counts.low (n := code.length + 29) (by omega)
    have value := Counts.value (n := code.length + 29) (by omega)
    have direct := Counts.inline (n := code.length + 29) (by omega)
    have signed := Counts.signed (n := code.length) (by omega)
    x86_walk linked ex room [top, ref, field, base, low, low29, none, value, direct, signed,
      Counts.biased, Counts.unbias, Counts.low28, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [linkSlot_eq], ?_,
      fun _ _ => rfl⟩, ?_, ?_, ?_, ?_, by simp [calleeSaved, put_apply]⟩
    · rw [linkSlot_eq]; rfl
    all_goals simp [put_apply, BitVec.add_comm]

/-- A token was read, and the kept bytes are inserted next. -/
theorem deleteFound (linked : Linked p m) (room : StackRoom p 4112 192 0 sp) (top : r 4 = sp)
    (yes : r 0 = 1) (iter : readLE m (sp + 72#64) 8 = cur)
    (spill : readLE m (sp + 8#64) 4 = word (sizeField cap size)) (small : size < 2 ^ 31)
    (form : cap = 0 → size ≤ 28) :
    CheckedArrives p ⟨delete + 425, r, f, m, fs⟩ (fun t =>
      t.pc = (if cap = 0 then delete + 149 else delete + 451) ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 6 = word (sizeField cap size) ∧ t.regs 12 = cur ∧
      ∀ j ∈ [3, 4, 13, 14, 15], t.regs j = r j) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have bound : sizeField cap size < 2 ^ 32 := by unfold sizeField; split <;> omega
  have low := Counts.low bound
  have value := Counts.value (n := sizeField cap size) (by omega)
  have direct := Counts.inline (n := sizeField cap size) (by omega)
  have nonzero : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 8 1#64))) == 0#64) = false := by decide
  by_cases none : cap = 0
  · have le : sizeField cap size ≤ 28 := by
      rw [sizeField, ite_eq_left none]
      exact form none
    x86_steps 2 linked ex room [top, yes, iter, spill, low, value, direct, le, nonzero,
      Counts.low28, decide_true, Bool.false_eq_true, ↓reduceIte] 149
    refine ⟨by dsimp only; decide, _, .refl, ?_, rfl, rfl, ?_, ?_, by simp [put_apply]⟩
    · simp [none]
    all_goals simp [put_apply]
  · have le : decide (sizeField cap size ≤ 28) = false := by
      rw [sizeField, ite_eq_right none]
      exact Counts.biased size
    x86_steps 2 linked ex room [top, yes, iter, spill, low, value, direct, le, nonzero,
      Counts.low28, Bool.false_eq_true, ↓reduceIte] 451
    refine ⟨by dsimp only; decide, _, .refl, ?_, rfl, rfl, ?_, ?_, by simp [put_apply]⟩
    · simp [none]
    all_goals simp [put_apply]

/-- No token was read. -/
theorem deleteLast (linked : Linked p m) (no : r 0 = 0) :
    CheckedArrives p ⟨delete + 425, r, f, m, fs⟩ (fun t => t.pc = delete + 895 ∧
      t.fsBase = fs ∧ t.mem = m ∧ t.regs = r) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  x86_block linked 895
  x86_norm [no]
  have zero : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 8 0#64))) == 0#64) = true := by decide
  simp only [zero, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.CheckSig
