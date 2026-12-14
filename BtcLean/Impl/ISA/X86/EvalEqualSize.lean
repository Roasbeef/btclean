import BtcLean.Impl.ISA.X86.EvalEqualSelect
import BtcLean.Impl.ISA.X86.StackCopyData

/-!
  # A zero- or one-byte allocation in the spare header

  The x86-64 caller clears the third header before branching on
  the selected vector length. The empty path bypasses allocation.

  Checked claims:
  * A true vector reaches operator new with size one and link +17952.
  * An empty vector takes the cold branch with a null destination.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Equal

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

variable {array left right fn : Word}

private def sizePiece := isa_region coreAMD64EvalScript 17910 42
private def zeroPiece := isa_region coreAMD64EvalScript 18129 7

/-- The clear, branch and nonempty allocation are contiguous. -/
def sizeCode := sizePiece.val

/-- The empty-vector arm sets the null pointer without a call. -/
def nullCode := zeroPiece.val

/-- Both pieces belong to the same linked equality handler. -/
theorem size_eq : sizeCode = region coreAMD64EvalScript 17910 42 ∧
    nullCode = region coreAMD64EvalScript 18129 7 :=
  ⟨sizePiece.property, zeroPiece.property⟩

/-- The selected vector, free slot, saved byte and length are
available at the allocator call or the direct empty continuation. -/
def SlotRequest (m : Memory) (r : Nat → Word) (fs slot : Word) (yes : Bool) (t : State) : Prop :=
  t.fsBase = fs ∧ t.regs 3 = slot ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧
  t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 15 = (if yes then 1 else 0) ∧
  if yes then
    t.pc = coreAMD64OperatorNewBase ∧ t.regs 4 = r 4 - 8 ∧ t.regs 7 = 1 ∧
    t.mem = storeLE 8 (StackCopy.cleared m slot) (r 4 - 8) (coreAMD64EvalScriptBase + 17952)
  else
    t.pc = coreAMD64EvalScriptBase + 17955 ∧ t.regs 4 = r 4 ∧ t.regs 1 = 0 ∧
    t.mem = StackCopy.cleared m slot

/-- The real vector length and cleared spare slot choose a one-byte
request on success and an empty header on failure. -/
theorem sizeSlot (yes : Bool) (mapped : Mapped base sizeCode m)
    (arm : Mapped (base + 219) nullCode m)
    (site : base = coreAMD64EvalScriptBase + 17910)
    (ex : UserSpan p.executable base sizeCode.size)
    (small : UserSpan p.executable (base + 219) nullCode.size)
    (len : readLE m (r 14 + 8) 8 - readLE m (r 14) 8 = if yes then 1 else 0)
    (read : UserSpan p.readable (r 14) 24) (dest : UserSpan p.writable (r 3) 24)
    (save : UserSpan p.writable (r 4 - 8) 8) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t => SlotRequest m r fs (r 3) yes t) := by
  simp only [SlotRequest, StackCopy.cleared, BitVec.add_zero]
  x86_block mapped
  simp only [zeroAdd, addZero]
  have first : UserSpan p.readable (r 14) 8 := by simpa using read.field 0 8 (by decide)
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
  cases yes
  · have eq : readLE m (r 14 + 8) 8 = readLE m (r 14) 8 := by
      rw [← BitVec.sub_add_cancel (readLE m (r 14 + 8) 8) (readLE m (r 14) 8), len]
      simp
    rw [ite_eq_left (by simpa using eq)]
    have a := Eval.mapStore (v := 0) arm small (dest.field 16 8 (by decide))
    have b := Eval.mapStore (v := 0) (Eval.mapStore (v := 0) a small lo) small
      (dest.field 8 8 (by decide))
    change CheckedArrives p ⟨base + 219, _, _, _, _⟩ _
    generalize entry : base + 219 = start at b small ⊢
    rw [← BitVec.add_zero start]
    x86_block b
    rw [← entry, site]
    exact ⟨show (coreAMD64EvalScriptBase + 17955).toNat < 2 ^ 47 from by decide,
      _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, len, rfl, rfl, rfl, rfl⟩
  have ne : readLE m (r 14 + 8) 8 ≠ readLE m (r 14) 8 := by
    intro bad
    rw [bad] at len
    simp at len
  rw [ite_eq_right (by simpa using ne)]
  x86_block kept
  rw [len, ite_eq_right (by decide)]
  x86_block kept
  subst base
  exact ⟨save, show coreAMD64OperatorNewBase.toNat < 2 ^ 47 from by decide,
    _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Equal
