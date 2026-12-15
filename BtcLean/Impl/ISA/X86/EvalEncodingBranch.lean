import BtcLean.Impl.ISA.X86.EvalSignatureSpace

/-!
  # The signature temporary and deletion count branches

  The caller tests the stored count before reusing any other
  field of the temporary. With flags clear either deletion count
  leads to the signature encoding test.

  Checked claims:
  * The unsigned count selects the actual release path above 28.
  * Both possible deletion counts continue with the same memory.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Encoding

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

/-- At +552 the physical size of the temporary decides whether
its indirect buffer needs a call to free. -/
theorem temporary (code : Mapped base coreAMD64EvalCheckSig m)
    (ex : UserSpan p.executable base coreAMD64EvalCheckSig.size)
    (top : r 4 = sp) (count : readLE m (sp + 108) 4 = word n)
    (read : UserSpan p.readable (sp + 108) 4) (small : n ≤ 784) :
    CheckedArrives p ⟨base + 552, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if n ≤ 28 then 563 else 832) ∧
      t.fsBase = fs ∧ t.mem = m ∧ t.regs = r) := by
  x86_block code
  simp only [top, zeroAdd, count]
  refine ⟨read, ?_⟩
  rw [Barrier.above]
  by_cases direct : n ≤ 28
  · rw [ite_eq_right (by simp [word]; omega)]
    exact ⟨(ex.2 563 (by decide +kernel)).1, _, .refl, by simp [direct], rfl, rfl, rfl⟩
  rw [ite_eq_left (by simp [word]; omega)]
  exact ⟨(ex.2 832 (by decide +kernel)).1, _, .refl, by simp [direct], rfl, rfl, rfl⟩

/-- A zero deletion count jumps to the encoding call. With one
deletion and flags clear the second test reaches the same PC. -/
theorem deletionCount (code : Mapped base coreAMD64EvalCheckSig m)
    (ex : UserSpan p.executable base coreAMD64EvalCheckSig.size)
    (count : r 0 = word n) (bound : n ≤ 1) (clear : r 13 = 0) :
    CheckedArrives p ⟨base + 563, r, f, m, fs⟩ (fun t =>
      t.pc = base + 648 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs = r) := by
  x86_block code
  rw [count]
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · exact ⟨(ex.2 648 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (by decide +kernel)]
  x86_block code
  rw [clear]
  exact ⟨(ex.2 648 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Encoding
