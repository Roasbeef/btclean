import BtcLean.Impl.ISA.RV64.CoreLegacyInput

/-!
  # The registers after the inputs of an RV64 legacy hash

  They stay fixed while the outputs are written.

  Checked claims:
  * Any code that keeps these registers keeps the facts.
-/

namespace BtcLean.Impl.ISA.RV64.CoreLegacy

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.WitnessHash

variable {sp tx gp tp : Word} {a b : Nat → Word} {i : Nat}

/-- The registers that are live after the inputs. -/
structure Rest (sp tx gp tp : Word) (i : Nat) (g : Nat → Word) : Prop where
  /-- The stack pointer. -/
  top : g 2 = sp
  /-- The global pointer. -/
  gp : g 3 = gp
  /-- The thread pointer. -/
  tp : g 4 = tp
  /-- The hash context. -/
  hash : g 20 = sp + mainAt
  /-- The transaction. -/
  tx : g 21 = tx
  /-- The signed position. -/
  signed : g 27 = word i

/-- These registers are callee-saved. -/
theorem Rest.same (h : Rest sp tx gp tp i a) (same : ∀ q ∈ [2, 3, 4, 20, 21, 27], b q = a q) :
    Rest sp tx gp tp i b :=
  ⟨(same 2 (by simp)).trans h.top, (same 3 (by simp)).trans h.gp, (same 4 (by simp)).trans h.tp,
    (same 20 (by simp)).trans h.hash, (same 21 (by simp)).trans h.tx,
    (same 27 (by simp)).trans h.signed⟩

end BtcLean.Impl.ISA.RV64.CoreLegacy
