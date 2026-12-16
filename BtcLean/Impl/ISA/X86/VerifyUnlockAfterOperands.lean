import BtcLean.Impl.ISA.X86.VerifyUnlockOperands

/-!
  # The two operand releases for every admissible comparison reply

  This continuation keeps all four hash scratch choices in their
  original order. The variable comparison result, register values
  and scratch are chosen only after the actual import call.

  Checked claims:
  * Both releases execute in sequence, leaving the original stack
    pair and the computed Boolean at the selection block.
  * A continuation can use that same response and the reached states.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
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

open Core.StackItems (prior Contents Owned restrictFresh)

variable {invoked : State} {ret : Word}

open Scan (Framed)

variable {volatile : Nat → Word} {out first second pop : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The actual hash and comparison calls, all admissible responses,
and the two linked operand releases precede the stated continuation. -/
def ComparedThrough (sig hash signature key : List UInt8)
    (more : Word → Word → Word → Word → State → State → Prop) : Prop :=
  HashThrough sig hash signature key fun array ptr address fresh call result =>
    ∃ target invoked, AtCompare hash signature key ptr address array fresh
      call result target invoked ∧ LibraryEntry invoked (coreAMD64EvalScriptBase + 18118) ∧
      ∀ ret, CompareReply invoked ret → ∀ scratch volatile,
        let back := compareReturn invoked ret scratch volatile
        CompareBack array ret target back ∧ ∃ out u,
          Compared hash signature key ptr address array fresh target back out ∧
          ReleasedOperands hash signature key ptr address array fresh target out u ∧
          more array ptr address fresh target u

/-- The checked script under the selected two-push input returns
from deleting both comparison operands. The actual Boolean and
the unread signature opcode survive for every allowed reply. -/
theorem afterOperands {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun _ _ _ _ _ _ => True) := by
  apply (compareCommitment seq pk size).extend
  intro array ptr address fresh last ctor back call ripemd done fin result fourth h _ _ _
  rintro ⟨target, invoked, selected, library, choices⟩
  obtain ⟨_, dup, earlier⟩ := h.pool seq size
  refine ⟨target, invoked, selected, library, fun ret reply scratch volatile => ?_⟩
  obtain ⟨abi, out, tested⟩ := choices ret reply scratch volatile
  obtain ⟨u, released⟩ := tested.released selected.prior size dup earlier
  exact ⟨abi, out, u, tested, released, trivial⟩

/-- The continuation extends the reached comparison route without
changing the calls or the order of the reply choices. -/
theorem ComparedThrough.extend
    {P Q : Word → Word → Word → Word → State → State → Prop}
    (h : ComparedThrough sig hash signature key P)
    (step : ∀ {array ptr address fresh call result target invoked out u},
      AtCompare hash signature key ptr address array fresh call result target invoked →
      ReleasedOperands hash signature key ptr address array fresh target out u →
      P array ptr address fresh target u → Q array ptr address fresh target u) :
    ComparedThrough sig hash signature key Q := by
  apply HashThrough.extend h
  intro array ptr address fresh last ctor back call ripemd done fin result fourth _ _ _ _
  rintro ⟨target, invoked, selected, library, choices⟩
  refine ⟨target, invoked, selected, library, fun ret reply scratch volatile => ?_⟩
  obtain ⟨abi, out, u, tested, released, more⟩ := choices ret reply scratch volatile
  exact ⟨abi, out, u, tested, released, step selected released more⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
