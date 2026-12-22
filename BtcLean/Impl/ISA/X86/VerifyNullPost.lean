import BtcLean.Impl.ISA.X86.VerifyNullBooleanExit
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerControl

/-!
  # The x86-64 continuation after an empty signature

  The helper succeeds and stores false in the interpreter's output byte.
  The original two slots, stack limit and final loop fields are still live.

  Checked claims:
  * The loaded image supplies the interpreter and sized delete at their linked addresses.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash key : List UInt8} {flags : Script.Flags} {m : Memory}
  {origin done first t next back : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The helper returns success to the last CHECKSIG with a false byte,
the original key and null signature, and its caller's loop fields. -/
structure NullPost (flags : Script.Flags) (hash key : List UInt8) (origin done : State) : Prop where
  /-- The helper returned to the opcode's actual successor. -/
  pc : done.pc = coreAMD64EvalScriptBase + 13704
  /-- The return register indicates success and the decision byte is false. -/
  result : done.regs 0 = 1 ∧ readLE done.mem (sp + 178) 1 = 0
  /-- The original interpreter must discard its four stack arguments. -/
  frame : done.regs 4 = sp - 32 ∧ done.fsBase = 0x6000 ∧ done.directionFlag = false ∧
    done.regs 5 = sp + 1840 ∧ done.regs 12 = registers 6
  /-- The two occupied slots still lie in the four-slot main array. -/
  head : Core.Output.Header done.mem (sp + 1984#64) (Core.SequencePool.headers 4)
    (Core.SequencePool.headers 4 + 48) (Core.SequencePool.headers 4 + 96)
  /-- Only the key in the second slot owns a payload. -/
  pair : Eval.Payload.Initial.Entries permissions live done.mem (Core.SequencePool.headers 4) 4
    [(0, []), (keySlot, key)]
  /-- Both original callers and the conditional backup remain available. -/
  caller : NullOriginal flags key origin done.mem
  /-- The loaded image remains available outside the helper's scratch. -/
  source : NullSource hash done.mem true
  /-- The reached handler retains all control and reader fields for interpreter exit. -/
  control : FalseControl done.mem
  /-- The current opcode is CHECKSIG. -/
  opcode : readLE done.mem (sp + 180#64) 4 = 172

/-- Both EvalScript and sized delete are mapped at their linked addresses. -/
theorem NullSource.inputCode {deep : Bool} (src : NullSource hash m deep)
    (size : hash.length = 20) :
    Mapped coreAMD64EvalScriptBase coreAMD64EvalScript m ∧
    Mapped coreAMD64SizedDeleteBase coreAMD64SizedDelete m := by
  have ok := ordered ((Spend.keyHashLength size).le.trans (by decide))
  exact ⟨src.loaded (Segment.mappedWith (i := imageIndex coreAMD64EvalScriptBase) ok rfl)
    (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide),
    src.loaded (Segment.mappedWith (i := imageIndex coreAMD64SizedDeleteBase) ok rfl)
      (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
