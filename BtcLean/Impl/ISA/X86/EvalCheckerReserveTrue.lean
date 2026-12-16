import BtcLean.Impl.ISA.X86.EvalCheckerSelectTrue

/-!
  # Reserving the true CHECKSIG vector on x86-64

  The one-byte static vector requires a separate allocation.
  The destination header is cleared before the call.

  Checked claims:
  * The call requests one byte at the original stack pointer.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

private def reserveTrue := isa_region coreAMD64EvalScript 13880 46

/-- The hot path through the one-byte allocation call. -/
def trueCode := reserveTrue.val

/-- The allocation path is an exact slice of the original interpreter. -/
theorem true_eq : trueCode = region coreAMD64EvalScript 13880 46 := reserveTrue.property

/-- The true vector requires a one-byte allocation at the checked service. -/
theorem clearTrue (mapped : Mapped base trueCode m)
    (site : base = coreAMD64EvalScriptBase + 13880)
    (ex : UserSpan p.executable base trueCode.size)
    (header : Output.Header m (r 13) data (data + 1) (data + 1))
    (read : UserSpan p.readable (r 13) 24) (dest : UserSpan p.writable (r 3) 24)
    (push : UserSpan p.writable (r 4 - 8) 8) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ fun t =>
      t.pc = coreAMD64OperatorNewBase ∧ t.fsBase = fs ∧
      t.regs 4 = r 4 - 8 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧
      t.regs 3 = r 3 ∧ t.regs 13 = r 13 ∧ t.regs 7 = 1 ∧ t.regs 15 = 1 ∧
      t.mem = storeLE 8 (StackCopy.cleared m (r 3)) (r 4 - 8)
        (coreAMD64EvalScriptBase + 13923) := by
  simp only [StackCopy.cleared, BitVec.add_zero]
  x86_block mapped
  simp only [zeroAdd, addZero]
  have first : UserSpan p.readable (r 13) 8 := by simpa using read.field 0 8 (by decide)
  refine ⟨read.field 8 8 (by decide), first, dest.field 16 8 (by decide), ?_⟩
  have init := Eval.mapStore (v := 0) mapped ex (dest.field 16 8 (by decide))
  x86_block init
  simp only [zeroAdd, addZero]
  have slot : UserSpan p.writable (r 3) 16 := by simpa using dest.field 0 16 (by decide)
  have lo : UserSpan p.writable (r 3) 8 := by simpa using dest.field 0 8 (by decide)
  refine ⟨slot, ?_⟩
  have kept := Eval.mapStore (v := 0) (Eval.mapStore (v := 0) init ex lo) ex
    (dest.field 8 8 (by decide))
  x86_block kept
  erw [header.1, header.2.1, BitVec.add_comm data, BitVec.add_sub_cancel]
  rw [ite_eq_right (by simp)]
  x86_block kept
  rw [BitVec.add_sub_cancel, ite_eq_right (by decide)]
  x86_block kept
  subst base
  exact ⟨push, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
