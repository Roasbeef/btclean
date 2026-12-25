import BtcLean.Impl.ISA.Core.ScriptPieces
import BtcLean.Script.SigOps.PayToScriptHash

/-!
  # One step of the push-only test

  Core's IsPushOnly reads a script token by token. These are the facts about
  the reference function that one round of the loop needs.

  Checked claims:
  * A script with an unreadable token is not push-only.
  * Otherwise the opcode and the rest of the script decide.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Script

variable {bytes rest : List UInt8} {tok : Token}

/-- An unreadable token ends the test. -/
theorem pushOnly_none (read : Scan.read bytes = none) (some : bytes ≠ []) :
    isPushOnly bytes = false := by
  cases bytes with
  | nil => exact absurd rfl some
  | cons op tail =>
    replace read : Token.read op tail = none := read
    rw [isPushOnly]
    split
    · rfl
    · rename_i good
      rw [read] at good
      cases good

/-- A token must be a push, and the rest of the script must be push-only. -/
theorem pushOnly_some (read : Scan.read bytes = some (tok, rest)) :
    isPushOnly bytes = (decide (tok.opcode.toNat ≤ 0x60) && isPushOnly rest) := by
  cases bytes with
  | nil => cases read
  | cons op tail =>
    replace read : Token.read op tail = some (tok, rest) := read
    rw [isPushOnly, (Token.read_consumes read).1]
    split
    · rename_i bad
      rw [read] at bad
      cases bad
    · rename_i _ _ good
      rw [read] at good
      cases good
      rfl

end BtcLean.Impl.ISA.Core
