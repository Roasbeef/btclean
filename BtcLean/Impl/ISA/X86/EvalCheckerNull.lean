import BtcLean.Impl.ISA.X86.EvalCheckerSelect

/-!
  # Initialize the false CHECKSIG slot

  The length computation reads the two pointers in the false
  vector. The zero branch bypasses the allocation call.

  Checked claims:
  * The checked branch clears the first slot and returns to +13926
    with zero length and a null data pointer.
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

private def reserve := isa_region coreAMD64EvalScript 13880 29
private def emptyArm := isa_region coreAMD64EvalScript 14072 7

/-- The linked length comparison follows the capacity test. -/
def reserveCode := reserve.val

/-- The cold block zeroes ECX before rejoining the header writes. -/
def emptyCode := emptyArm.val

/-- Both regions come from the original interpreter image. -/
theorem reserve_eq : reserveCode = region coreAMD64EvalScript 13880 29 ∧
    emptyCode = region coreAMD64EvalScript 14072 7 :=
  ⟨reserve.property, emptyArm.property⟩

/-- The false vector has null bounds, so the caller clears all
three destination words and takes the zero-length arm. -/
theorem clearFalse (mapped : Mapped base reserveCode m)
    (arm : Mapped (base + 192) emptyCode m)
    (site : base = coreAMD64EvalScriptBase + 13880)
    (ex : UserSpan p.executable base reserveCode.size)
    (small : UserSpan p.executable (base + 192) emptyCode.size)
    (nulls : Output.Header m (r 13) 0 0 0)
    (read : UserSpan p.readable (r 13) 24) (dest : UserSpan p.writable (r 3) 24) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ fun t =>
      t.pc = coreAMD64EvalScriptBase + 13926 ∧ t.fsBase = fs ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧
      t.regs 3 = r 3 ∧ t.regs 13 = r 13 ∧ t.regs 1 = 0 ∧ t.regs 15 = 0 ∧
      t.mem = StackCopy.cleared m (r 3) := by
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
  erw [nulls.1, nulls.2.1, ite_eq_left (by decide)]
  have a := Eval.mapStore (v := 0) arm small (dest.field 16 8 (by decide))
  have b := Eval.mapStore (v := 0) (Eval.mapStore (v := 0) a small lo) small
    (dest.field 8 8 (by decide))
  change CheckedArrives p ⟨base + 192, _, _, _, _⟩ _
  generalize entry : base + 192 = start at b small ⊢
  rw [← BitVec.add_zero start]
  x86_block b
  rw [← entry, site]
  exact ⟨show (coreAMD64EvalScriptBase + 13926).toNat < 2 ^ 47 from by decide,
    _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
