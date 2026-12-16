import BtcLean.Impl.ISA.X86.EvalLegacyOutputCount

/-!
  # Selection of ordinary outputs

  The signing index is compared with the current output index. A
  mismatch tests the SINGLE flag. When that bit is clear both branches
  reach the same load from the transaction's output vector.

  Checked claims:
  * The comparison and optional flag test preserve every register and memory byte.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

/-- A clear SINGLE flag sends every output to the actual vector,
including indices that differ from the selected signing input. -/
theorem outputChoice (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (off : (r 14).truncate 8 = 0)
    (read : UserSpan p.readable (sp + 24) 4) :
    CheckedArrives p ⟨base + 2061, r, f, m, fs⟩ (fun t =>
      t.pc = base + 2067 ∧ t.mem = m ∧ t.regs = r ∧ t.fsBase = fs) := by
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨read, ?_⟩
  split_ifs
  · x86_block code
    simp (config := { decide := true }) only [off, ↓reduceIte]
    exact ⟨(ex.2 2067 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩
  exact ⟨(ex.2 2067 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
