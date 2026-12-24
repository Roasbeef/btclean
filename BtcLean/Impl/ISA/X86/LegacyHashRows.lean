import BtcLean.Impl.ISA.X86.EvalLegacyModeBlank
import BtcLean.Impl.ISA.X86.LegacyHashSteps

/-!
  # The live registers of the x86-64 legacy output loop

  The loop keeps its position and its limits in callee-saved registers.

  Checked claims:
  * The registers survive a call.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyAny

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)
open WitnessHash

variable {sp tx : Word} {j n : Nat} {method : UInt8}

/-- The live registers in the output loop. -/
structure Rows (sp tx : Word) (method : UInt8) (j n : Nat) (g : Nat → Word) : Prop where
  /-- The position. -/
  index : g 3 = word j
  /-- The distance of the record. -/
  dist : g 5 = word (40 * j)
  /-- The number of outputs that are written. -/
  count : g 12 = word n
  /-- The hash context. -/
  hash : g 13 = sp + mainAt
  /-- Whether the mode is SINGLE. -/
  flag : (g 14).truncate 8 = LegacyHash.singleFlag method
  /-- The transaction. -/
  tx : g 15 = tx

/-- These registers are callee-saved. -/
theorem Rows.saved {a b : Nat → Word} (h : Rows sp tx method j n a)
    (same : ∀ q ∈ saved, b q = a q) : Rows sp tx method j n b :=
  ⟨(same 3 (by decide)).trans h.index, (same 5 (by decide)).trans h.dist,
    (same 12 (by decide)).trans h.count, (same 13 (by decide)).trans h.hash,
    (same 14 (by decide)).symm ▸ h.flag, (same 15 (by decide)).trans h.tx⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyAny
