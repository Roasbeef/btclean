import BtcLean.Impl.ISA.Core.ScriptPieces
import BtcLean.Impl.ISA.X86.CoreTapscriptPieces
import BtcLean.Impl.ISA.X86.CoreTapscriptScanEnv
import BtcLean.Script.OpSuccess

/-!
  # The ends of the OP_SUCCESS scan on x86-64

  The scan of ExecuteWitnessScript leaves at one of three places, one for
  each outcome of the reference scan of BIP342. A malformed script stores
  BAD_OPCODE. An OP_SUCCESS stores OK, or DISCOURAGE_OP_SUCCESS when the
  caller asks for it. A script that parses to its end goes on to the size
  test of the stack.

  Checked claims:
  * One read of the reader decides one step of the reference scan.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Witness (executeEntry)
open BtcLean.Script (OpSuccessScan)
open StackBlock (spots)

/-- Where each outcome of the scan leaves, with the memory `h` before the status. -/
def ScanStop (sp obj err w first last : Word) (h : Memory) : OpSuccessScan → State → Prop
  | .exhausted, t => t.pc = executeEntry + 695 ∧ t.regs 12 = sp + 52#64 ∧ t.regs 14 = obj ∧
      t.mem = h
  | .malformed, t => t.pc = executeEntry + 416 ∧ t.regs 15 = 0 ∧ t.regs 12 = last ∧
      t.regs 14 = first ∧ t.mem = storeLE 4 h err 15
  | .found, t => t.regs 12 = last ∧ t.regs 14 = first ∧
      if w &&& 524288#64 = 0 then t.pc = executeEntry + 416 ∧ (t.regs 15).truncate 8 = 1 ∧
        t.mem = storeLE 4 h err 0
      else t.pc = executeEntry + 413 ∧ t.mem = storeLE 4 h err 35

/-- The end of the scan of `bytes` that starts with memory `m`. -/
def ScanDone (fs sp obj err w first last q : Word) (m : Memory) (bytes : List UInt8)
    (t : State) : Prop :=
  t.fsBase = fs ∧ t.directionFlag = false ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 144#64 ∧
    t.regs 13 = q ∧ ∃ h, Changes (spots sp scanSlots) m h ∧
      ScanStop sp obj err w first last h (OpSuccessScan.scan bytes) t

variable {fs sp obj err w first last q : Word} {m m' : Memory} {bytes : List UInt8} {t : State}

/-- Earlier writes to the same slots can be added. -/
theorem ScanDone.before (h : ScanDone fs sp obj err w first last q m bytes t)
    (same : Changes (spots sp scanSlots) m' m) :
    ScanDone fs sp obj err w first last q m' bytes t := by
  obtain ⟨a, b, c, d, e, heap, keep, stop⟩ := h
  exact ⟨a, b, c, d, e, heap, same.trans keep, stop⟩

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

end BtcLean.Impl.ISA.X86.CoreTapscript
