import BtcLean.Impl.ISA.X86.EvalDeletionCount

/-!
  # The indexed byte copy in FindAndDelete

  This inner loop runs only for a nonempty fragment. The same
  input used for the bounds check supplies the current byte.

  Checked claims:
  * One iteration reads and stores exactly the current indexed byte.
  * The index advances by one and the loop exits at the requested width.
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

/-- Each checked iteration copies one retained byte, preserves
the scan state, and either advances or finishes the fragment. -/
theorem retainByte {i : Nat} (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (src : r 3 = data) (dest : r 11 = atByte)
    (index : r 0 = word i) (count : r 12 = word n)
    (read : UserSpan p.readable data n) (write : UserSpan p.writable atByte n)
    (bound : n ≤ 25) (hi : i < n) :
    CheckedArrives p ⟨base + 240, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if i + 1 = n then 257 else 240) ∧ t.fsBase = fs ∧
      t.mem = storeLE 1 m (atByte + word i) (readLE m (data + word i) 1) ∧
      t.regs 4 = r 4 ∧ t.regs 3 = data ∧ t.regs 11 = atByte ∧
      t.regs 0 = word (i + 1) ∧ t.regs 12 = word n ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  x86_block code
  simp only [src, dest, index, zeroAdd, addZero]
  refine ⟨read.field i 1 hi, write.field i 1 hi, ?_⟩
  have safe := (Payload.textAway write ex).storeField i 1 hi
  have written := code.afterStore 1 (readLE m (data + word i) 1) safe
  x86_block written
  rw [index, Core.Copy.succWord, count]
  by_cases last : i + 1 = n
  · rw [last, ite_eq_right (by simp)]
    exact ⟨(ex.2 257 (by decide +kernel)).1, _, .refl, by simp, rfl, rfl, rfl,
      src, dest, rfl, count, rfl, rfl, rfl⟩
  have ne : word n ≠ word (i + 1) := mt (Core.Copy.word_eq (by omega) hi).mp (Ne.symm last)
  rw [ite_eq_left (by simpa using ne)]
  exact ⟨(ex.2 240 (by decide +kernel)).1, _, .refl, by simp [last], rfl, rfl, rfl,
    src, dest, rfl, count, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Deletion
