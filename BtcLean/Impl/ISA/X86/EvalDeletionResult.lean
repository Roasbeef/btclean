import BtcLean.Impl.ISA.X86.EvalDeletionAgain

/-!
  # Testing the deletion count on exhaustion

  The return count is bounded by one. A zero count bypasses
  publication entirely. Its extra free test sees the actual inline
  temporary length, so this path contains no external release.

  Checked claims:
  * One match selects the result-copy branch.
  * No match keeps the source object and all memory unchanged.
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

/-- R13D is tested at the exhausted reader. Only a nonzero count
enters the publication branch and neither outcome changes memory. -/
theorem resultBranch (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (count : r 13 = word n) (bound : n ≤ 1) :
    CheckedArrives p ⟨base + 895, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if n = 0 then 1136 else 904) ∧
      t.fsBase = fs ∧ t.mem = m ∧ t.regs = r) := by
  x86_block code
  rw [count]
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · exact ⟨(ex.2 1136 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩
  exact ⟨(ex.2 904 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

/-- A retained 25-byte script is inline. With zero matches its
temporary requires no deallocation before the epilogue. -/
theorem noMatch (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (top : r 4 = sp) (read : UserSpan p.readable (sp + 8) 4)
    (count : readLE m (sp + 8) 4 = 25) :
    CheckedArrives p ⟨base + 1136, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1095 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs = r) := by
  x86_block code
  simp only [top, zeroAdd, count]
  exact ⟨read, (ex.2 1095 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Deletion
