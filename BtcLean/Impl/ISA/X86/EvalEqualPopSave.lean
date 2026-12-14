import BtcLean.Impl.ISA.X86.EvalEqualPopCall

/-!
  # Saved registers in Core's x86-64 popstack helper

  The helper saves the frame pointer, stack object and canary below
  the link. The following test consumes the same stack argument.

  Checked claims:
  * `popSave` reaches the end read at helper offset +20.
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

/-- The popstack spills below the caller's link, based at the low end
of the helper's reserved frame. -/
def popSaves (m : Memory) (low bp stack guard : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (low + 32) bp) (low + 24) stack) (low + 8) guard

/-- The checked helper saves RBX and RBP, installs its canary and
preserves RDI for the subsequent vector read. -/
theorem popSave {low : Word}
    (code : Mapped coreAMD64PopStackBase coreAMD64PopStack m)
    (ex : UserSpan p.executable coreAMD64PopStackBase coreAMD64PopStack.size)
    (top : r 4 = low + 40) (rbx : r 3 = stack) (arg : r 7 = stack)
    (write : UserSpan p.writable low 40) (guard : UserSpan p.readable (fs + 40) 8)
    (away : DisjointRead low 40 (fs + 40) 8) :
    CheckedArrives p ⟨coreAMD64PopStackBase + 0, r, f, m, fs⟩ fun t =>
      t.pc = coreAMD64PopStackBase + 20 ∧ t.fsBase = fs ∧ t.regs 4 = low ∧
      t.regs 12 = r 12 ∧ t.regs 7 = stack ∧
      t.mem = popSaves m low (r 5) stack (readLE m (fs + 40) 8) := by
  x86_block code
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨write.field 32 8 (by decide), ?_⟩
  have frame := Eval.mapStore (v := r 5) code ex (write.field 32 8 (by decide))
  x86_block frame
  simp only [rbx, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨write.field 24 8 (by decide), ?_⟩
  have saved := Eval.mapStore (v := stack) frame ex (write.field 24 8 (by decide))
  x86_block saved
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨guard, write.field 8 8 (by decide), ?_⟩
  erw [(away.storeField 24 8 (by decide)).read_store, (away.storeField 32 8 (by decide)).read_store]
  exact ⟨(ex.2 20 (by decide)).1, _, .refl, rfl, rfl, BitVec.add_zero _, rfl, arg, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Equal
