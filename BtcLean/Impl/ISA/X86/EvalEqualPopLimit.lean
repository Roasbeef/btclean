import BtcLean.Impl.ISA.X86.EvalEqualPopStack

/-!
  # The resumed stack-limit check after EQUALVERIFY

  The matching arm reenters the shared count block after its three
  initial loads. RBX supplied the main object and both alternate
  bounds have already been loaded.

  Checked claims:
  * `popLimit` checks two main items and no alternate items.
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

/-- After popstack the linked depth check observes two main elements
and no alternate elements and permits another iteration. -/
theorem popLimit (code : Mapped base body m)
    (ex : UserSpan p.executable base body.size)
    (main : r 0 = stack) (first : r 15 = 0) (last : r 13 = 0)
    (read : UserSpan p.readable stack 24)
    (head : Output.Header m stack array (array + 48#64) (array + 96#64)) :
    CheckedArrives p ⟨base + 659, r, f, m, fs⟩ fun t =>
      t.pc = base + 723 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧
      t.regs 5 = r 5 ∧ t.regs 12 = r 12 := by
  x86_block code
  simp only [main, first, last, zeroAdd, addZero]
  refine ⟨Spend.xSlot read (by decide), by simpa using read.field 0 8 (by decide), ?_⟩
  rw [head.1, head.2.1, BitVec.add_comm array (48#64), BitVec.add_sub_cancel]
  rw [ite_eq_right (by decide)]
  exact ⟨(ex.2 723 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Equal
