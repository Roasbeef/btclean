import BtcLean.Impl.ISA.RV64.CoreEvalSpend
import BtcLean.Impl.ISA.RV64.CoreScriptHashCallData

/-!
  # The transaction behind a VerifyScript call on RV64

  VerifyScript passes its checker and its flags on to each EvalScript call.

  Checked claims:
  * Each of these calls describes the same input of the same transaction.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open CoreSpend
open CoreEval (EvalCall EvalSpend TimelockMethods)
open BtcLean.Script (CheckContext)

/-- The arguments describe one input of a transaction. -/
structure VerifySpend (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (R : VerifyCall) (table tx cache : Word) (ctx : CheckContext)
    (flags : Script.Flags) : Prop where
  /-- The checker and all objects behind it. -/
  spend : Spending p H lib S base R.checker table tx cache ctx .base
  /-- The first method of the checker is the ECDSA check. -/
  entry : readLE base table 8 = checkRule
  /-- Its table entry can be read. -/
  entryRead : DataAccess p.readable table 8
  /-- It is in use. -/
  entryOwn : H.Owned base table 8
  /-- It is not on the stack. -/
  entryAway : Apart S (table, 8)
  /-- The entries of the two timelock checks. -/
  timelocks : TimelockMethods p H S base table
  /-- The flags in Core's encoding. -/
  flagsArg : R.flags = X86.Eval.Consensus.argument flags

variable {p : Permissions} {H : Heap (Data p)} {S : Word × Nat} {base : Memory} {R : VerifyCall}
  {table tx cache : Word} {ctx : CheckContext} {flags : Script.Flags} {E : EvalCall}

/-- An EvalScript call with the same checker and flags. -/
theorem VerifySpend.eval (h : VerifySpend p H lib S base R table tx cache ctx flags)
    (checker : E.checker = R.checker) (same : E.flags = R.flags) (version : E.version = 0) :
    EvalSpend p H lib S base E table tx cache ctx flags .base :=
  ⟨checker ▸ h.spend, h.entry, h.entryRead, h.entryOwn, h.entryAway, h.timelocks,
    same.trans h.flagsArg,
    .inl rfl, version.trans (by decide)⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
