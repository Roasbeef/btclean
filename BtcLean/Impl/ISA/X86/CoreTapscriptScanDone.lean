import BtcLean.Impl.ISA.Core.ScriptPieces
import BtcLean.Impl.ISA.Spend.SuccessScan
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
  * Earlier writes to the slots of the scan can be added to its end.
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

end BtcLean.Impl.ISA.X86.CoreTapscript
