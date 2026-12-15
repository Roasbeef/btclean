import BtcLean.Impl.ISA.X86.EvalDeletionSpill

/-!
  # Consuming the matching key hash push

  Only the canonical 21-byte push at offset two can match.
  Advancing over this push leaves two locking instructions,
  too short for another copy of the pattern.

  Checked claims:
  * The match advances the saved cursor by 21 and adds one deletion.
  * The next length test rejects a second consecutive match.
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

/-- The full 21-byte match advances the cursor to the last two bytes.
The actual code retries the direct size test before entering the reader. -/
theorem consume (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (read : UserSpan p.readable (r 4) 8) (store : UserSpan p.writable (r 4 + 72) 8)
    (count : readLE m (r 4) 8 = 21) (cursor : r 3 = data)
    (aft : r 15 - (data + 21) = 2) (prior : r 13 = 0)
    (tag : r 6 = 21) (size : r 7 = 21) :
    CheckedArrives p ⟨base + 528, r, f, m, fs⟩ (fun t =>
      t.pc = base + 377 ∧ t.fsBase = fs ∧ t.mem = storeLE 8 m (r 4 + 72) (data + 21) ∧
      t.regs 4 = r 4 ∧ t.regs 3 = data + 21 ∧ t.regs 5 = 2 ∧ t.regs 12 = 2 ∧
      t.regs 13 = 1 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  x86_block code
  simp only [zeroAdd, addZero, count, cursor, aft, prior]
  refine ⟨read, store, ?_⟩
  have saved := code.afterStore 8 (data + 21) (Payload.textAway store ex)
  x86_block saved
  simp only [tag]
  rw [ite_eq_right (by decide)]
  x86_block saved
  simp only [size]
  rw [ite_eq_left (by decide)]
  exact ⟨(ex.2 377 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Deletion
