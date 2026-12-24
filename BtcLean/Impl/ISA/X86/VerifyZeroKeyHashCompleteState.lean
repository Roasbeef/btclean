import BtcLean.Impl.ISA.X86.VerifyZeroKeyHashDepth
import BtcLean.Impl.ISA.X86.VerifyUnlockHashComplete

/-!
  # The empty-key stack after OP_HASH160

  Recording the requests in order ties the published digest to the
  empty key.

  Checked claims:
  * The digest publication record preserves the signature and the null
    key.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (reader)
open StackItems (Items)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {signature sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

open StackItems

variable {array fresh pos : Word}
  {call result returned request alloc stub copied released after ended : State}
  {r : Nat → Word}

/-- Both source and destination are owned on the exact execution
path from the hash return through memmove. The array's occupied
end is not advanced until the caller publishes the filled slot. -/
def ZeroKeyCopyPath (hash signature : List UInt8) (array fresh : Word)
    (call result copied : State) : Prop :=
  ∃ returned request alloc stub,
    ZeroKeyRemoved hash signature array fresh call result returned ∧
    Recycled signature [] (signatureSlot signature) 0 array fresh returned request alloc ∧
    AtTransfer array fresh alloc stub ∧
    Transferred signature [] (signatureSlot signature) 0 array fresh stub copied

/-- The real caller has published the digest, released its original
temporary and checked the new combined depth. -/
structure ZeroKeyHashComplete (hash signature : List UInt8) (array fresh : Word)
    (call result ended : State) : Prop where
  /-- The response, transfer and both releases belong to one execution. -/
  via : ∃ copied released after,
    ZeroKeyCopyPath hash signature array fresh call result copied ∧
    Released signature [] (signatureSlot signature) 0 array fresh copied released after ∧
    DepthChecked after ended
  /-- Execution is ready to advance the completed opcode position. -/
  pc : ended.pc = coreAMD64EvalScriptBase + 723
  /-- The pointer, upper bound and two operation charges are retained. -/
  control : ∃ r, ended.fsBase = 0x6000 ∧ Eval.Live sp (r 6) ended.regs ∧
    Control r (readLE call.mem (sp + 108#64) 4) ended.mem
  /-- The original two entries are below the independent computed hash. -/
  stack : ItemStack permissions live ended.mem sp array 4
    (hashItems (signatureSlot signature) 0 fresh signature [])
  /-- The expected hash push and following checks remain unread. -/
  rest : Core.ScriptRange ended.mem (data + 2) (data + 25) (20 :: (hash ++ [136, 172]))
  /-- The loader and counter still permit another payload allocation. -/
  supply : Supply ended.mem 3

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
