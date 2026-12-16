import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanDecision

/-!
  # RV64 caller frames after publishing the Boolean

  Publication changes the vector ends. Only one temporary length
  is written inside the interpreter frame. Neither return area is affected.

  Checked claims:
  * All reads outside four small regions are preserved.
  * Both caller frames and the same loop registers survive the branch.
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

/-- The two publication stores, initialized slot, optional
payload and saved length preserve every disjoint read. -/
theorem Decided.read {a : Word} {n : Nat}
    (run : Decided hash signature key ptr address array s t)
    (finish : DisjointRead (sp + 64) 8 a n)
    (slot : DisjointRead (headers 4 + 48) 24 a n)
    (scratch : DisjointRead (child sp + 120) 8 a n)
    (data : DisjointRead (payload 2) 1 a n) :
    readLE t.mem a n = readLE s.mem a n := by
  obtain ⟨_, _, _, _, _, _, _, mem⟩ := run
  rw [mem, commitBoolean]
  erw [finish.read_store, (slot.storeField 8 8 (by decide)).read_store]
  exact filledBoolean_read _ _ slot scratch data

/-- Both branches preserve the two stack frames and the
interpreter registers of the original locking call. -/
theorem Decided.caller (run : Decided hash signature key ptr address array s t)
    (pair : AfterPair hash signature key ptr address array s) :
    ∃ r, r 10 = sp + 56 ∧ r 11 = 0x3000 ∧ Caller r t.mem ∧
      Registers r (child sp) (0x10000 + 25) 3 t.regs := by
  have same : PreservesCaller s.mem t.mem := by
    intro a fit low gap
    apply run.read <;> exact callerAway fit low gap (by decide)
  obtain ⟨_, _, _, _, _, loop, _⟩ := run
  obtain ⟨_, _, _, _, _, state⟩ := pair
  have before := state.preserved (t := ⟨t.pc, t.regs, s.mem⟩) rfl loop
  obtain ⟨r, dst, obj, caller, regs⟩ := before.caller
  exact ⟨r, dst, obj, caller.change same, regs⟩

/-- Both branches reach their linked destinations with the
actual locking caller, the verifier's empty copy and both sets
of saved registers still available for the two returns. -/
theorem branchCaller {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    OperandsThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array _ _ s =>
        ∃ t, Decided hash signature.data key.data ptr address array s t ∧
          ∃ r, r 10 = sp + 56 ∧ r 11 = 0x3000 ∧ Caller r t.mem ∧
            Registers r (child sp) (0x10000 + 25) 3 t.regs) := by
  apply (branchBoolean seq pk size).extend
  rintro ptr address array fresh out z call t s _ _ _ _ _ _ run ⟨v, tested⟩
  exact ⟨v, tested, tested.caller run.2.1⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
