import BtcLean.Impl.ISA.Core.WitnessParts
import BtcLean.Impl.ISA.Spend.WitnessRules
import BtcLean.Impl.ISA.X86.ScriptHashRules

/-!
  # The rule for a native witness program

  Checked claims:
  * Once both scripts have run, only an empty unlocking script leads to the
    witness program. Its result is the result of the whole spend.
  * For version 0 the locking script is simple.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.ISA.Core (program_notHash)
open BtcLean.Impl.ISA.Spend (SimpleScript versionZeroScript)
open BtcLean.Script (SpendChecker verifyScriptBy verifyWitnessProgramBy)

variable {sc : SpendChecker} {flags : Script.Flags} {sig lock program : List UInt8}
  {witness stack rows : List (List UInt8)} {version : Nat}

/-- The rule for a locking script that is a witness program, once both scripts
have run. -/
theorem verify_program (on : flags.witness = true)
    (some : Script.witnessProgram? lock = some (version, program))
    (first : Script.eval flags .base (sc.signatureChecker none none) 0 sig [] = .ok stack)
    (second : Script.eval flags .base (sc.signatureChecker none none) 0 lock stack = .ok rows)
    (top : topTrue rows = true) :
    verifyScriptBy flags sc sig lock witness =
      if sig = [] then verifyWitnessProgramBy flags sc witness version program false
      else .error .witnessMalleated := by
  unfold verifyScriptBy
  rw [legacyStacks_top first second, top, on, some, program_notHash some]
  by_cases empty : sig = []
  · cases verdict : verifyWitnessProgramBy flags sc witness version program false <;>
      simp [empty, verdict, bind, Except.bind, Except.map]
  · simp [empty, bind, Except.bind]

/-- OP_0 and the push are two simple tokens. -/
theorem versionZero_simple (high : program.length ≤ 40) :
    SimpleScript 2 (versionZeroScript program) := by
  have push : SimpleScript 1 (Script.pushEncoding program) := by
    simpa using SimpleScript.done.push (n := 0) (data := program) (by omega)
  exact .token (Script.Token.read_pushEncoding (data := []) (by decide) _) (.inl (by decide)) push

/-- The flag word has 32 bits. -/
theorem flagsWord (flags : Script.Flags) :
    ((Eval.Consensus.argument flags).truncate 32).zeroExtend 64 =
      Eval.Consensus.argument flags := by
  cases flags
  decide +revert +kernel

end BtcLean.Impl.ISA.X86.ScriptHash
