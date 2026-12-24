import BtcLean.Impl.ISA.X86.VerifyZeroKeyEqualAt
import BtcLean.Impl.ISA.X86.VerifyUnlockEqualEntry

/-!
  # The two physical comparison operands

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The actual dispatch retains independent 20-byte digest and literal vectors.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

open Eval.Payload (SpareInputs SpareStack SpareCalls SpareReady withBuffer spareLive)
open Eval.Payload.Sequence (inserting spareKept)
open StackCopy (DataAllocation)

variable {loop ready copied placed : State} {dst : Word}

open Eval.Payload (SecondCall SecondPath ReadKeeps)

variable {checked next start entry : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked loop enters OP_EQUALVERIFY after the same push.
The digest is in slot two and the commitment is in slot three. -/
def AtZeroKeyEqualVerify (hash signature : List UInt8) (array fresh : Word)
    (call result target : State) : Prop :=
  let items := hashItems (signatureSlot signature) 0 fresh signature [] ++
      [(Core.SequencePool.payload 3, hash)]
  (∃ checked next entry, ZeroKeyCommitment hash signature array fresh
    call result checked ∧ ZeroKeyEqualLoop hash array items checked next ∧
    ZeroKeyEqualAt hash array items next entry target) ∧
  target.pc = coreAMD64EvalScriptBase + 3342 ∧
  Core.Output.Holds target.mem (array + 48) fresh (fresh + 20) (Hash160.hash160 []) ∧
  Core.Output.Holds target.mem (array + 72) (Core.SequencePool.payload 3)
    (Core.SequencePool.payload 3 + 20) hash ∧
  DisjointRead fresh 20 (Core.SequencePool.payload 3) 20

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
