import BtcLean.Impl.ISA.X86.CheckSigCheckerEnter
import BtcLean.Impl.ISA.X86.CheckSigRequest
import BtcLean.Impl.ISA.X86.CheckSigSpendingLater
import BtcLean.Impl.ISA.X86.EvalConsensusMask
import BtcLean.Impl.ISA.X86.InterpreterCallData
import BtcLean.Impl.ISA.X86.InterpreterTimelockMethods

/-!
  # The arguments of EvalScript for the signature check on x86-64

  The caller of EvalScript passes a checker object, the signature version
  and the verification flags. CHECKSIG hands them on to EvalChecksig. The
  timelock opcodes call two further methods of the checker.

  Checked claims:
  * `EvalSpend.versions`, `EvalSpend.notTap`: under this contract the call
    does not run a tapscript.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (SigVersion CheckContext)

/-- The arguments describe one input of a transaction. -/
structure EvalSpend (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (E : EvalCall) (table tx cache : Word) (ctx : CheckContext)
    (flags : Script.Flags) (version : SigVersion) : Prop where
  /-- The checker and all objects behind it. -/
  spend : Spending p H lib S base E.checker table tx cache ctx version
  /-- The first method of the checker is the ECDSA check. -/
  entry : readLE base table 8 = checkRule
  /-- Its table entry can be read. -/
  entryRead : UserSpan p.readable table 8
  /-- It is in use. -/
  entryOwn : H.Owned base table 8
  /-- It is not on the stack. -/
  entryAway : Apart S (table, 8)
  /-- The two methods for timelocks are Core's. -/
  timelocks : TimelockMethods p H S base table
  /-- The flags in Core's encoding. -/
  flagsArg : E.flags = Eval.Consensus.argument flags
  /-- An ECDSA signature version. -/
  ecdsa : version = .base ∨ version = .witnessV0
  /-- Its encoding. -/
  versionArg : E.version = versionWord version

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {E : EvalCall} {table tx cache : Word} {ctx : CheckContext} {flags : Script.Flags}
  {version : SigVersion}

/-- The version is one of the two for ECDSA. -/
theorem EvalSpend.versions
    (h : EvalSpend p H lib S base E table tx cache ctx flags version) :
    E.version = 0 ∨ E.version = 1 := by
  rw [h.versionArg, versionWord]
  split
  · exact .inl rfl
  · exact .inr rfl

/-- So it is not tapscript. -/
theorem EvalSpend.notTap
    (h : EvalSpend p H lib S base E table tx cache ctx flags version) : E.version ≠ 3#64 := by
  rcases h.versions with eq | eq <;> rw [eq] <;> decide

end BtcLean.Impl.ISA.X86.Interpreter
