import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanReady

/-!
  # RV64 Core prepares the equality result

  Both comparison outcomes use the same source byte bounds and
  allocator model. Only the nonempty case reaches operator new.

  Checked claims:
  * The selected key and commitment determine the request after both pops.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked path from the last release through selection
and optional allocation keeps the original stack pointer and
the same memory as the four initialization stores. -/
def PreparedBoolean (hash signature key : List UInt8) (ptr address array : Word)
    (s u : State) : Prop :=
  let bit := decide (Hash160.hash160 key = hash)
  array = headers 4 ∧
  (∃ t, Choice bit s t ∧ BooleanReady (retained ptr address array signature key) bit t u) ∧
  ImageAt hash u.mem ∧ DepthRegs s.regs u.regs ∧ u.mem = clearedBoolean s.mem bit ∧
  readLE u.mem (child sp + 120) 8 = booleanLength bit

/-- The run chooses the initialized source and, only for a match,
obtains a fresh one-byte result buffer. It reaches the linked header
stores with the comparison still in s0. -/
theorem AfterPair.prepareFrom {ctx : LoopFrame}
    (pair : AfterPair hash signature key ptr address array s ctx)
    (origin : HandlerHistory sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) (sa : signature.length ≤ 520) (kb : key.length ≤ 520) :
    ∃ u, PreparedBoolean hash signature key ptr address array s u := by
  have arr := (origin.reuse sa kb).1
  have state := pair.2.2.2.2.2
  obtain ⟨_, _, _, regs⟩ := state.regs
  obtain ⟨t, choice⟩ := pair.choose size arr
  obtain ⟨u, ready⟩ := choice.provide state.image size regs.1.1 (origin.booleanSpace sa kb)
  have ⟨path, _, _, _, _, _, saved, heap, value⟩ := choice
  have ⟨_, _, _, _, _, keep, mem⟩ := ready
  refine ⟨u, arr, ⟨t, choice, ready⟩, ?_, saved.trans keep,
    mem.trans heap, ?_⟩
  · rw [mem]
    exact state.image.trace path
  rw [mem, value]

/-- The original equality return prepares the same conditional value. -/
theorem AfterPair.prepare
    (pair : AfterPair hash signature key ptr address array s)
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) (sa : signature.length ≤ 520) (kb : key.length ≤ 520) :
    ∃ u, PreparedBoolean hash signature key ptr address array s u :=
  pair.prepareFrom origin.history size sa kb

/-- For all hash scratch choices and every permitted comparison
response, the selected key and the locking commitment determine
whether the actual linked path allocates a Boolean byte. -/
theorem prepareBoolean {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    OperandsThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array _ _ s =>
        ∃ u, PreparedBoolean hash signature.data key.data ptr address array s u) := by
  apply (afterOperands seq pk size).extend
  intro ptr address array fresh out z call t s _ origin _ _ _ _ run _
  exact run.2.1.prepare origin size (seq.bounds signature (by simp)).2
    (seq.bounds key (by simp)).2

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
