import BtcLean.Impl.ISA.Core.ScriptPieces
import BtcLean.Script.SigOps.PayToScriptHash

/-!
  # One step of the push-only test

  Core's IsPushOnly reads a script token by token. These are the facts about
  the reference function that one round of the loop needs.

  Checked claims:
  * A script with an unreadable token is not push-only.
  * Otherwise the opcode and the rest of the script decide.
  * The two results of Core's token reader say which case holds.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)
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

/-- The two results of the reader and what they say about the script. -/
theorem pushOnly_result {bytes : List UInt8} {ptr cursor opcode value : Word}
    (result : ReadResult bytes ptr cursor opcode value) (some : bytes ≠ []) :
    ∃ op : Nat, op < 256 ∧ (value = 0 ∨ value = 1) ∧ opcode = word op ∧
      if value = 1 ∧ op ≤ 0x60 then ∃ j, 0 < j ∧ j ≤ bytes.length ∧
        cursor = ptr + word j ∧ isPushOnly bytes = isPushOnly (bytes.drop j)
      else isPushOnly bytes = false := by
  unfold ReadResult at result
  split at result
  · rename_i read
    obtain ⟨rfl, rfl, -⟩ := result
    exact ⟨255, by decide, .inl rfl, rfl, by
      rw [ite_eq_right (by decide)]
      exact pushOnly_none read some⟩
  · rename_i tok rest read
    obtain ⟨rfl, rfl, rfl⟩ := result
    obtain ⟨tail, pos, fit, -⟩ := separators_some read
    refine ⟨tok.opcode.toNat, tok.opcode.toNat_lt, .inr rfl, rfl, ?_⟩
    rw [pushOnly_some read, tail]
    by_cases small : tok.opcode.toNat ≤ 0x60
    · rw [ite_eq_left ⟨rfl, small⟩]
      exact ⟨tok.byteSize, pos, fit, rfl, by simp [small]⟩
    · rw [ite_eq_right fun h => small h.2]
      simp [small]

end BtcLean.Impl.ISA.Core
