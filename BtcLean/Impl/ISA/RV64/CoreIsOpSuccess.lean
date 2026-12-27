import BtcLean.Impl.ISA.CoreTapscriptImages
import BtcLean.Impl.ISA.RV64.CoreEvalWord
import BtcLean.Impl.ISA.RV64.CoreReader
import BtcLean.Script.OpSuccess

/-!
  # Core's test for OP_SUCCESS on RV64

  For the opcodes from 98 to 153 the function reads one bit of a constant in
  the read-only data.

  Checked claims:
  * `isOpSuccess`: the result is one for the opcodes that BIP342 lists and zero for the others.
  * The function writes only to the stack below the caller's frame.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend hiding Linked
open CoreSha (saved)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp cell guard back : Word} {g r : Nat → Word}
  {op : Nat} {u : State}

/-- The function is mapped and executable. -/
def TestLinked (p : Permissions) (m : Memory) : Prop :=
  Mapped coreRV64IsOpSuccessBase coreRV64IsOpSuccess m ∧
    TextAccess p coreRV64IsOpSuccessBase coreRV64IsOpSuccess.size

/-- The address of the constant with one bit for each opcode from 98 on. -/
abbrev bitsAt : Word := 0x9b0550#64

/-- The constant. -/
abbrev successBits : Word := 69833964646301697#64

/-- The frame of the function below its caller. -/
def testSlots : List (Word × Nat) := [(18446744073709551584#64, 32)]

/-- The table entry of the stack guard, relative to the function. -/
private theorem testGuard : coreRV64IsOpSuccessBase + 7016816#64 = guardSlot := by decide

/-- The address of the constant, relative to the function. -/
private theorem testBits : coreRV64IsOpSuccessBase + 3525672#64 = bitsAt := by decide

/-- The value of the opcodes above 153. -/
private theorem highValue : ∀ op < 256, 153 < op →
    (if (((word op + 18446744073709551429#64).truncate 32).signExtend 64).toNat < 68
      then 1#64 else 0#64) = if Script.isOpSuccess (UInt8.ofNat op) then 1#64 else 0#64 := by
  decide +kernel

/-- The value of the opcodes from 98 to 153. -/
private theorem bitValue : ∀ op < 256, 97 < op → op ≤ 153 →
    successBits >>> (((word op + 18446744073709551518#64).truncate 32).signExtend 64
      &&& 63#64).toNat &&& 1#64 =
        if Script.isOpSuccess (UInt8.ofNat op) then 1#64 else 0#64 := by
  decide +kernel

/-- The other opcodes up to 97 are not in the list. -/
private theorem lowValue : ∀ op < 256, op ≤ 97 → op ≠ 80 →
    (if Script.isOpSuccess (UInt8.ofNat op) then 1#64 else 0#64) = 0#64 := by
  decide +kernel

/-- The stack check and the return. -/
private theorem testLeave (code : Mapped coreRV64IsOpSuccessBase coreRV64IsOpSuccess m)
    (ex : TextAccess p coreRV64IsOpSuccessBase coreRV64IsOpSuccess.size)
    (room : Room p 67520 176 0 sp) (read : DataAccess p.readable cell 8)
    (value : readLE m cell 8 = guard) (even : back.toNat % 2 = 0)
    (top : r 2 = sp + 18446744073709551584#64) (at_ : r 14 = cell)
    (copy : readLE m (sp + 18446744073709551592#64) 8 = guard)
    (link : readLE m (sp + 18446744073709551608#64) 8 = back) :
    CheckedArrives p ⟨coreRV64IsOpSuccessBase + 66, r, m⟩ fun t =>
      t.pc = back ∧ t.regs 2 = sp ∧ (∀ j ∈ saved, t.regs j = r j) ∧ t.regs 10 = r 10 ∧
        t.mem = m := by
  rv_steps 2 code ex room [top, at_, copy, link, value, beq_self_eq_true, bne]
  exact ⟨_, .refl, even_link even, by simp [put_apply], by simp [saved, put_apply],
    by simp [put_apply], rfl⟩

/-- A call of IsOpSuccess for the opcode at offset 20 of the caller's frame. -/
theorem isOpSuccess (linked : TestLinked p u.mem)
    (call : Calling sp g m coreRV64IsOpSuccessBase back u) (even : back.toNat % 2 = 0)
    (room : Room p 67520 176 0 sp)
    (seen : GuardSeen p u.mem (sp - BitVec.ofNat 64 67520) (67520 + 176) cell guard)
    (arg : u.regs 10 = sp + 20#64) (small : op < 256)
    (opcode : readLE u.mem (sp + 20#64) 4 = word op) (bitsRead : DataAccess p.readable bitsAt 8)
    (bits : readLE u.mem bitsAt 8 = successBits)
    (away : DisjointRead (sp - BitVec.ofNat 64 67520) (67520 + 176) bitsAt 8) :
    ∃ v, CheckedTrace p u v ∧ CallSite sp g back v ∧ Changes (spots sp testSlots) u.mem v.mem ∧
      v.regs 10 = if Script.isOpSuccess (UInt8.ofNat op) then 1 else 0 := by
  obtain ⟨code, ex⟩ := linked
  have s1 := seen.slotRead
  have s2 := seen.read
  obtain ⟨pc, r, m1⟩ := u
  obtain ⟨rfl, rfl, link, top, kept⟩ := call
  dsimp only at *
  suffices h : CheckedArrives p ⟨coreRV64IsOpSuccessBase, r, m1⟩ (fun t =>
      Changes (spots sp testSlots) m1 t.mem ∧ t.regs 2 = sp ∧ (∀ j ∈ saved, t.regs j = r j) ∧
        t.pc = back ∧ t.regs 10 = if Script.isOpSuccess (UInt8.ofNat op) then 1 else 0) by
    obtain ⟨t, path, change, topT, keep, pc, result⟩ := h
    exact ⟨t, path, ⟨pc, topT, fun j mem => (keep j mem).trans (kept j mem)⟩, change, result⟩
  have value : ((word op).truncate 32).signExtend 64 = word op :=
    X86.Counts.signed (by omega)
  have num : (word op).toNat = op := X86.Counts.value (by omega)
  have e80 : (word op == 80#64) = decide (op = 80) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, num]
    rfl
  have built : Changes (spots sp testSlots) m1
      (storeLE 8 (storeLE 8 m1 (sp + 18446744073709551592#64) guard)
        (sp + 18446744073709551608#64) back) :=
    X86.StackReads.spot (X86.StackReads.spot .refl _ (by decide)) _ (by decide)
  have leave {f : Nat → Word} (code : Mapped coreRV64IsOpSuccessBase coreRV64IsOpSuccess
      (storeLE 8 (storeLE 8 m1 (sp + 18446744073709551592#64) guard)
        (sp + 18446744073709551608#64) back))
      (top : f 2 = sp + 18446744073709551584#64) (at_ : f 14 = cell)
      (keep : ∀ j ∈ saved, f j = r j)
      (result : f 10 = if Script.isOpSuccess (UInt8.ofNat op) then 1 else 0) :
      CheckedArrives p ⟨coreRV64IsOpSuccessBase + 66, f,
        storeLE 8 (storeLE 8 m1 (sp + 18446744073709551592#64) guard)
          (sp + 18446744073709551608#64) back⟩ (fun t =>
      Changes (spots sp testSlots) m1 t.mem ∧ t.regs 2 = sp ∧ (∀ j ∈ saved, t.regs j = r j) ∧
        t.pc = back ∧ t.regs 10 = if Script.isOpSuccess (UInt8.ofNat op) then 1 else 0) := by
    obtain ⟨t, path, pc, topT, keepT, valueT, memT⟩ := testLeave code ex room s2
      (guard := guard)
      (by simp (disch := decide) only [X86.StackReads.foreign seen.gap, seen.value]) even top at_
      (by simp (disch := decide) only [X86.StackReads.skip, X86.StackReads.eight])
      (X86.StackReads.eight _ _ _)
    exact ⟨t, path, memT ▸ built, topT, fun j mem => (keepT j mem).trans (keep j mem), pc,
      valueT.trans result⟩
  rw [show coreRV64IsOpSuccessBase = coreRV64IsOpSuccessBase + 0 by decide]
  rv_steps 1 code ex room [top, arg, testGuard, opcode, value, e80, seen.slot, seen.value, link,
    X86.StackReads.foreign seen.slotGap, X86.StackReads.foreign seen.gap]
  by_cases one : op = 80
  · subst one
    rv_steps 2 code ex room [top, link, value, e80, decide_true] 66
    refine leave code ?_ ?_ ?_ ?_ <;>
      simp [saved, put_apply, show Script.isOpSuccess 80 = true from by decide]
  by_cases high : 153 < op
  · rv_steps 4 code ex room [top, link, value, e80, one, num, high] 66
    refine leave code ?_ ?_ ?_ ?_
    iterate 3 simp [saved, put_apply]
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte]
    exact (if_congr Iff.rfl rfl rfl).trans (highValue op small high)
  by_cases low : op ≤ 97
  · rv_steps 4 code ex room [top, link, value, e80, one, num, high, low] 66
    refine leave code ?_ ?_ ?_ ?_
    iterate 3 simp [saved, put_apply]
    exact (lowValue op small low one).symm
  · rv_steps 5 code ex room [top, link, value, e80, one, num, high, low, testBits, bits,
      X86.StackReads.foreign away] 66
    refine leave code ?_ ?_ ?_ ?_
    iterate 3 simp [saved, put_apply]
    exact bitValue op small (by omega) (by omega)

end BtcLean.Impl.ISA.RV64.CoreTapscript
