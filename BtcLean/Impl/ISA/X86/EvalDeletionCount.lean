import BtcLean.Impl.ISA.X86.EvalDeletionShift

/-!
  # Updating both retained-byte counts

  The prevector length is part of the result object. A second
  four-byte spill carries the same size into the next loop test.
  The preceding zero-count move preserves the original field.

  Checked claims:
  * The checked addition uses the size field and the fragment width.
  * Both stores publish the sum before the empty-range test.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Deletion

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

/-- The first store records the new spill and the second updates
the inline prevector count. -/
def counted (m : Memory) (sp : Word) (k : Nat) : Memory :=
  storeLE 4 (storeLE 4 m (sp + 8) (word k)) (sp + 108) (word k)

/-- The two size updates publish the exact retained length with
the input pointers, deletion count and stack intact. -/
theorem retainCount (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (rsp : r 4 = sp) (len : r 5 = word n) (room : h + n ≤ 25)
    (size : readLE m (sp + 108) 4 = word h)
    (read : UserSpan p.readable (sp + 108) 4) (write : UserSpan p.writable sp 112) :
    CheckedArrives p ⟨base + 209, r, f, m, fs⟩ (fun t =>
      t.pc = base + 221 ∧ t.fsBase = fs ∧ t.mem = counted m sp (h + n) ∧
      t.regs 4 = sp ∧ t.regs 3 = r 3 ∧ t.regs 12 = r 12 ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have safe := Payload.textAway write ex
  have sum : word n + word h = word (h + n) := by
    rw [BitVec.add_comm]
    exact (BitVec.ofNat_add _ _).symm
  x86_block code
  simp only [rsp, zeroAdd, len, size, sum, (Spend.signatureWord (show h + n ≤ 784 by omega)).1]
  refine ⟨read, Spend.xSlot write (by decide), ?_⟩
  have saved := code.afterStore 4 (word (h + n)) (safe.storeField 8 4 (by decide))
  x86_block saved
  simp only [rsp, zeroAdd]
  exact ⟨Spend.xSlot write (by decide), (ex.2 221 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, rsp, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Deletion
