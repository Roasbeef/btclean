import BtcLean.Impl.ISA.X86.EvalDeletionReader

/-!
  # Testing the reader return in FindAndDelete

  The exhausted cursor reaches the publication test directly.
  Successful reads restore the retained length from its own spill,
  independently of the amount the reader just consumed.

  Checked claims:
  * False and true return values branch to separate continuations.
  * A successful read with an inline result reaches the copy loop.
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

/-- The linked AL test branches to publication on false and to
the next loop setup on true. -/
theorem readerTest (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (ok : Bool) (res : r 0 = if ok then 1 else 0) :
    CheckedArrives p ⟨base + 425, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if ok then 433 else 895) ∧ t.fsBase = fs ∧
      t.mem = m ∧ t.regs = r) := by
  x86_block code
  rw [res]
  cases ok
  · exact ⟨(ex.2 895 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩
  exact ⟨(ex.2 433 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

/-- A successful parse reloads the advanced cursor and original
retained length before the checked jump back to the copy loop. -/
theorem readerAgain (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (rsp : r 4 = sp) (read : UserSpan p.readable sp 80)
    (count : readLE m (sp + 8) 4 = word n)
    (cursor : readLE m (sp + 72) 8 = data) (limit : n ≤ 25) :
    CheckedArrives p ⟨base + 433, r, f, m, fs⟩ (fun t =>
      t.pc = base + 149 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 6 = word n ∧ t.regs 12 = data ∧
      ∀ j, j ≠ 6 → j ≠ 12 → t.regs j = r j) := by
  x86_block code
  have cmp := directCount (show n ≤ 28 by omega)
  rw [Bool.not_eq_false'] at cmp
  simp only [rsp, zeroAdd, count, cursor, (Spend.signatureWord (show n ≤ 784 by omega)).1,
    show ((28 : Word).truncate 32).zeroExtend 64 = (28 : Word) from rfl, cmp, ↓reduceIte]
  refine ⟨read.field 8 4 (by decide), read.field 72 8 (by decide),
    (ex.2 149 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro j a b
  simp [put, a, b]

end BtcLean.Impl.ISA.X86.Eval.Deletion
