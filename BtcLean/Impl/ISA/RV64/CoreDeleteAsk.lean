import BtcLean.Impl.ISA.RV64.CoreDeleteLive
import BtcLean.Impl.ISA.RV64.CoreCalling
import BtcLean.Impl.ISA.HeapScriptSnoc

/-!
  # Reading the next opcode in FindAndDelete on RV64

  Checked claims:
  * GetScriptOp gets the iterator, the end of the script and the opcode's
    address.
  * Its result decides between one more pass and the end of the scan.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open X86 (Slots Counts.low Counts.value Counts.signed Counts.add)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {g r : Nat → Word}
  {sp script pattern last ptr cur : Word} {cap size found : Nat} {code : List UInt8}

/-- The call of GetScriptOp. -/
theorem deleteAsk (linked : Linked p m) (room : Room p 4096 224 0 sp)
    (live : DeleteLive g r sp script pattern last found) (args : Slots m sp (deleteArgs sp))
    (access : Span p.readable script 32) (align : script.toNat % 8 = 0)
    (source : HeapScript m script ptr cap code) (short : code.length < 2 ^ 30) :
    CheckedArrives p ⟨delete + 282, r, m⟩ (fun t =>
      Calling sp r m coreRV64GetOpBase (delete + 308) t ∧ t.regs 10 = sp + 64#64 ∧
      t.regs 11 = ptr + word code.length ∧ t.regs 12 = sp + 60#64 ∧ t.regs 13 = 0) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have a0 := first_access access align 8 (by decide) (by decide)
  have a28 := field_access access align 28#64 4 (by decide) (by decide)
  have arg : readLE m sp 8 = sp + 64#64 := by
    simpa using args (0, sp + 64#64) (by simp [deleteArgs])
  obtain ⟨top, r19, r20, r21, r23, r24, r26, gp, tp⟩ := live
  have sign := Counts.signed (n := code.length) (by omega)
  rcases source.form with ⟨short, rfl, rfl, field⟩ | ⟨-, block⟩
  · have value := Counts.value (n := code.length) (by omega)
    rv_steps 2 linked ex room [top, r20, r24, r26, field, value, sign, arg,
      shifts (n := code.length) (by omega), Nat.not_lt.mpr short]
    refine ⟨_, .refl, ⟨?_, rfl, rfl, top, ?_⟩, rfl, rfl, rfl, rfl⟩
    · dsimp only; decide
    · simp [saved, put_apply]
  · obtain ⟨field, base, -, -, -⟩ := block
    have value := Counts.value (n := code.length + 29) (by omega)
    have low := Counts.low (n := code.length + 29) (by omega)
    have sign2 := Counts.signed (n := code.length + 29) (by omega)
    have less : word (code.length + 29) + 18446744073709551587#64 = word code.length := by
      rw [← Counts.add, BitVec.add_assoc]
      exact BitVec.add_zero _
    rv_steps 3 linked ex room [top, r20, r24, r26, field, base, value, low, sign, sign2, less, arg,
      (by omega : 28 < code.length + 29)]
    refine ⟨_, .refl, ⟨?_, rfl, rfl, top, ?_⟩, rfl, rfl, rfl, rfl⟩
    · dsimp only; decide
    · simp [saved, put_apply]

/-- The two forms of the result have separate insertion heads. -/
def insertHead (cap : Nat) : Word := if cap = 0 then delete + 114 else delete + 316

/-- A token was read, and the kept bytes are inserted next. -/
theorem deleteFound (linked : Linked p m) (room : Room p 4096 224 0 sp)
    (live : DeleteLive g r sp script pattern last found)
    (yes : r 10 = 1) (iter : readLE m (sp + 64#64) 8 = cur)
    (field : r 22 = word (sizeField cap size)) (small : size < 2 ^ 31)
    (form : cap = 0 → size ≤ 28) :
    CheckedArrives p ⟨delete + 308, r, m⟩ (fun t => t.pc = insertHead cap ∧ t.mem = m ∧
      t.regs 27 = cur ∧ ∀ j ∈ [2, 3, 4, 8, 19, 20, 21, 22, 23, 24, 26], t.regs j = r j) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have value := Counts.value (n := sizeField cap size) (by unfold sizeField; split <;> omega)
  by_cases none : cap = 0
  · have le : sizeField cap size ≤ 28 := by rw [sizeField, ite_eq_left none]; exact form none
    rv_steps 2 linked ex room [live.top, live.small, yes, iter, field, value, le,
      show (1#64 == 0#64) = false from by decide]
    exact ⟨_, .refl, (ite_eq_left none).symm, rfl, rfl, by simp [put_apply]⟩
  · have gt : ¬ sizeField cap size ≤ 28 := by rw [sizeField, ite_eq_right none]; omega
    rv_steps 2 linked ex room [live.top, live.small, yes, iter, field, value, gt,
      show (1#64 == 0#64) = false from by decide]
    exact ⟨_, .refl, (ite_eq_right none).symm, rfl, rfl, by simp [put_apply]⟩

/-- No token was read. -/
theorem deleteLast (linked : Linked p m) (no : r 10 = 0) :
    CheckedArrives p ⟨delete + 308, r, m⟩ (fun t => t.pc = delete + 536 ∧ t.mem = m ∧
      t.regs = r) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  rv_steps 1 linked ex linked [no, beq_self_eq_true]
  exact ⟨_, .refl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
