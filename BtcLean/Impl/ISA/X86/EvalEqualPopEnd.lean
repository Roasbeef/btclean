import BtcLean.Impl.ISA.X86.EvalEqualPopCall

/-!
  # The three-vector popstack branch

  Both pointer loads come from the occupied stack header. The helper
  updates the end without changing the array or its physical capacity.

  Checked claims:
  * `popEnd` retreats the end and reaches the payload read.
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

/-- The checked nonempty path writes the address of the last slot
and keeps the old occupied end in RAX for both item bounds. -/
theorem popEnd (code : Mapped base coreAMD64PopStack m)
    (ex : UserSpan p.executable base coreAMD64PopStack.size)
    (arg : r 7 = stack)
    (head : Output.Header m stack array (array + 72#64) (array + 96#64))
    (read : UserSpan p.readable stack 24) (write : UserSpan p.writable stack 24) :
    CheckedArrives p ⟨base + 20, r, f, m, fs⟩ fun t =>
      t.pc = base + 41 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 12 = r 12 ∧
      t.regs 0 = array + 72 ∧ t.mem = storeLE 8 m (stack + 8) (array + 48) := by
  x86_block code
  simp only [arg, zeroAdd, addZero]
  have first : UserSpan p.readable stack 8 := by simpa using read.field 0 8 (by decide)
  refine ⟨read.field 8 8 (by decide), first, ?_⟩
  rw [head.1, head.2.1, ite_eq_right (by simp)]
  x86_block code
  simp only [arg, zeroAdd, BitVec.reduceNeg, BitVec.reduceAdd]
  exact ⟨write.field 8 8 (by decide), (ex.2 41 (by decide)).1, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Equal
