import BtcLean.Impl.ISA.Core.ScriptPieces
import BtcLean.Script.OpSuccess

/-!
  # One step of the OP_SUCCESS scan

  Core reads a tapscript with GetScriptOp and stops at the first OP_SUCCESS
  or at the first token that is cut off.

  Checked claims:
  * `scan_read`: one read of the reader decides one step of the reference scan of BIP342.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (OpSuccessScan)

variable {bytes : List UInt8}

/-- A failed read is a malformed script. -/
theorem scan_none (read : Scan.read bytes = none) (some : bytes ≠ []) :
    OpSuccessScan.scan bytes = .malformed := by
  cases bytes with
  | nil => exact absurd rfl some
  | cons op tail =>
    replace read : Script.Token.read op tail = none := read
    have plain : Script.isOpSuccess op = false := by
      cases h : Script.isOpSuccess op
      · rfl
      · rw [Script.read_of_isOpSuccess h] at read
        cases read
    rw [OpSuccessScan.scan]
    simp only [plain, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · rename_i good
      rw [read] at good
      cases good

/-- A whole token is either an OP_SUCCESS or is passed. -/
theorem scan_some {tok : Script.Token} {rest : List UInt8}
    (read : Scan.read bytes = some (tok, rest)) :
    OpSuccessScan.scan bytes = if Script.isOpSuccess tok.opcode then .found
      else OpSuccessScan.scan rest := by
  cases bytes with
  | nil => cases read
  | cons op tail =>
    replace read : Script.Token.read op tail = some (tok, rest) := read
    rw [OpSuccessScan.scan, (Script.Token.read_consumes read).1]
    split
    · rfl
    · split
      · rename_i bad
        rw [read] at bad
        cases bad
      · rename_i good
        rw [read] at good
        cases good
        rfl

/-- One read of the reader decides one step of the scan. -/
theorem scan_read {ptr cursor opcode value : Word}
    (result : Core.ReadResult bytes ptr cursor opcode value) (some : bytes ≠ []) :
    (value = 0 ∧ OpSuccessScan.scan bytes = .malformed) ∨
      (value = 1 ∧ ∃ op j, op < 256 ∧ opcode = word op ∧ 0 < j ∧ j ≤ bytes.length ∧
        cursor = ptr + word j ∧ OpSuccessScan.scan bytes =
          if Script.isOpSuccess (UInt8.ofNat op) then .found
          else OpSuccessScan.scan (bytes.drop j)) := by
  unfold Core.ReadResult at result
  split at result
  · rename_i read
    exact .inl ⟨result.1, scan_none read some⟩
  · rename_i tok rest read
    obtain ⟨one, rfl, rfl⟩ := result
    obtain ⟨tail, pos, fit, -⟩ := Core.separators_some read
    refine .inr ⟨one, tok.opcode.toNat, tok.byteSize, tok.opcode.toNat_lt, rfl, pos, fit, rfl, ?_⟩
    rw [scan_some read, tail, UInt8.ofNat_toNat]

end BtcLean.Impl.ISA.Spend
