import BtcLean.Impl.ISA.RV64.VerifyBackupActive
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCompared

/-!
  # RV64 flagged EQUALVERIFY comparison

  Use the next reader and opcode charge from the four actual
  stack items. The comparison call takes the digest and literal
  addresses from those operands.

  Checked claims:
  * The checked call reaches memcmp with two 20-byte arguments.
  * A permitted reply exists and every reply determines the correct bit.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open Verify

variable {r : Nat → Word} {m heap : Memory} {s t : State}
  {slot src buf a : Word} {xs : List UInt8} {n : Nat}
open VerifySequenceFixture (frames live bounded kept outside)
open VerifyWitness (low away fill)
open SequencePool (headers Earlier)
open StackItems (Items)
open BtcLean.Script (Flags)

variable {sig pk : List UInt8} {flags : Flags} {tokens : List Script.Token}
  {array ptr address : Word} {capacity : Nat} {items : Items}
  {signature key : Script.Token}
open StackItems (withRegion withItems Owned)
open Eval.Payload.Sequence (protect retain)
open VerifySequencePool (access)
open SequencePool (reader payload Reserved)

variable {cap d count : Nat}

open VerifySequenceFixture (range regs)

variable {rest hash : List UInt8} {op : UInt8}

variable {u v w : State} {fresh : Word}

variable {x z y out : State} {one two three four : Memory}
open KeyHash (Writing Finalizing RipemdWriting RipemdFinalizing ripemdFinalized
  LoopData HashFrame Hashed)
open KeyHash (Stacked HandlerHistory Continued PreservesCaller)
open Eval.Payload.Sequence (during InsertHeap)
open Eval.Payload (withBuffer)
open KeyHash (Reservation Supply LiteralRead Placed)
open VerifySequencePool (index)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (duringSpan retainedSpan protectSpan)
variable {left right : List UInt8} {next : Memory}
open KeyHash (LoopFrame Active ImageAt Controls hashItems)
open Eval.Payload.Sequence (Registers)
variable [supplied : Core.CallerMemory (BitVec 64)]
open KeyHash (Entered AtCompare Compared)
variable {call reply result : State}

/-- The checked EQUALVERIFY dispatch reaches the resolved comparison
service with the digest below the literal and the caller still live. -/
theorem Committed.compare
    (run : Committed flags hash left right ptr address array fresh s t out w z)
    (origin : HandlerHistory sig hash left right ptr address array fresh out)
    (size : hash.length = 20) :
    CheckedArrives permissions z (fun call =>
      AtCompare hash left right ptr address array call (lockingFrame flags s w)) := by
  have active := run.active origin size
  obtain ⟨_, _, placed⟩ := run.path
  obtain ⟨v, step, pc, _, ready⟩ :=
    active.advance placed.2.1 size (by decide) (active.image.suffix size)
  obtain ⟨u, next, entered⟩ :=
    ready.enter pc size (ready.image.suffix size) (by decide) rfl (by decide) (by decide)
      (by unfold Eval.CopiesOpcode; decide) (by decide) (fun _ => VerifySequenceFixture.access
        (by decide))
  rw [show Eval.opcodeOffset 136 2 = 1994 from by decide +kernel] at entered
  obtain ⟨_, stack, _⟩ := run.published.path
  obtain ⟨_, copy, _⟩ := stack.1
  obtain ⟨addr, _, _⟩ := copy.kept
  obtain ⟨call, path, request⟩ := entered.compare size addr
  exact ⟨call, (step.trans next).trans path, request⟩

/-- The same digest return and commitment push support every legal
comparison reply. Register s0 then records equality of the bytes. -/
theorem HashEntry.compare (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (seq : Spend.PushSequence sig [signature, key]) (size : hash.length = 20) :
    DigestThrough flags sig hash signature key ptr address array fresh t (fun out =>
      ∃ w z call, Committed flags hash signature.data key.data ptr address array fresh s t out w z ∧
        CheckedTrace permissions z call ∧
        AtCompare hash signature.data key.data ptr address array call (lockingFrame flags s w) ∧
        (∃ reply, Memcmp.Reply 20 call reply) ∧
        ∀ reply, Memcmp.Reply 20 call reply →
          CheckedArrives permissions reply (fun result =>
            Compared hash signature.data key.data ptr address array result
              (lockingFrame flags s w))) := by
  apply (h.stackHash seq size).extend
  rintro out done _ _ ⟨w, pub⟩
  obtain ⟨z, push⟩ := h.push seq size done pub
  obtain ⟨call, trace, reached⟩ := push.compare (h.history size done) size
  exact ⟨w, z, call, push, trace, reached, Memcmp.possible 20 call,
    fun _ answer => reached.test size answer⟩
end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
