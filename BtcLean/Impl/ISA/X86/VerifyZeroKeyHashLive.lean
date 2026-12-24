import BtcLean.Impl.ISA.X86.VerifyNullHashLive
import BtcLean.Impl.ISA.X86.VerifyZeroKeyShaInput

/-!
  # The operand stack across the two hash workspaces

  The hash routines can modify their own state and private scratch.
  The digest destination has its own interval.

  Checked claims:
  * Both services preserve the signature and both null key slots.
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
open Eval.Payload.Initial (zeroKeyItems)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {signature sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

variable {array fresh : Word} {items : Items} {count : Nat}

/-- The three items and the pending output survive both SHA services. -/
structure ZeroKeyLive (hash signature : List UInt8) (array : Word)
    (m : Memory) : Prop where
  /-- All six hash images survive both SHA responses. -/
  text : HashText m
  /-- The interpreter's linked bytes are present. -/
  code : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript m
  /-- The constructor can read its aligned initial vector. -/
  constants : Mapped coreAMD64Ripemd160IVBase coreAMD64Ripemd160IV m
  /-- The stack holds the signature, the empty key and its copy. -/
  stack : ItemStack permissions live m sp array 4
    (zeroKeyItems signature ++ [(0, [])])
  /-- The result vector still owns its twenty bytes. -/
  space : StackCopy.DataAllocation (Core.StackItems.withRegion
    (withItems live (zeroKeyItems signature ++ [(0, [])])) array 96)
    permissions (reader 20) 20
  /-- The result vector retains all three pointers. -/
  result : Core.Output.Header m (sp + 960#64) (reader 20) (reader 20 + 20)
    (reader 20 + 20)
  /-- SHA-256 has left the final digest destination alone. -/
  bytes : ∀ i : Nat, i < 20 → m (reader 20 + word i) = 0
  /-- The script still has its 23-byte suffix. -/
  rest : Core.ScriptRange m (data + 2) (data + 25) (20 :: (hash ++ [136, 172]))
  /-- The remaining heap and loader state survive both services. -/
  supply : Supply m 3

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
