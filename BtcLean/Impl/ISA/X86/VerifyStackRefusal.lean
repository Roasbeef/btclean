import BtcLean.Impl.ISA.X86.VerifyStackReply

/-!
  # EvalChecksig's refusal of a signature encoding on x86-64

  With BIP66 active the helper refuses a signature that is not strict DER.
  It writes the error and returns zero. The interpreter still holds both
  operands.

  Checked claims:
  * Both operands and their array keep their storage after the refusal.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (headers)
open KeyHash (flagMemory)
open StackItems (Items)

variable {flags : Script.Flags} {pk key signature : List UInt8} {token : Script.Token}
  {items : Items} {m : Memory} {s c z w : State} {capacity next : Nat}

/-- The state `w` after the helper has returned with a refusal. The state `c`
is the one after the opcode was read. -/
structure Refusal (c w : State) : Prop where
  /-- Control is at the instruction after the call. -/
  pc : w.pc = coreAMD64EvalScriptBase + 13704
  /-- The helper reports a failure in EAX. -/
  failed : (w.regs 0).truncate 32 = 0
  /-- The status names the DER error. -/
  status : (readLE w.mem (registers 9) 4).truncate 32 = 23
  /-- The four stack arguments are still in place. -/
  top : w.regs 4 = sp - 32
  /-- The interpreter's frame and script object are in their registers. -/
  frame : w.regs 5 = sp + 1840 ∧ w.regs 12 = registers 6
  /-- The thread base is unchanged. -/
  tls : w.fsBase = 0x6000
  /-- The direction flag is clear. -/
  direction : w.directionFlag = false
  /-- All other memory is intact. -/
  reads : ReplyReads c.mem w.mem

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
