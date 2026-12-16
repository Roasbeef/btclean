import BtcLean.Impl.ISA.RV64.VerifyKeyHashEqualPairStack

/-!
  # RV64 Core retains the signature and key after comparison

  The caller dispatches the fourth locking opcode and reaches
  both sized deletes on either comparison outcome.

  Checked claims:
  * Every comparison response leaves the original unlocking pair.
  * The operation count, byte cursor and allocator index are preserved.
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

/-- A checked return from memcmp tests its result before both
operand releases. The resulting active stack is precisely the
original pair and the allocator has passed the fourth item. -/
def Removed (hash signature key : List UInt8) (ptr address array : Word) (t last : State) :
    Prop :=
  (∃ u, CheckedTrace permissions t u ∧ Compared hash signature key ptr address array u ∧
    PairRemoved array u last) ∧
  AfterPair hash signature key ptr address array last ∧ VerifySequencePool.index last.mem = 4

/-- Keep all four primitive replies and every permitted comparison
reply in scope when continuing after the two operand releases. -/
def OperandsThrough (sig hash signature key : List UInt8)
    (next : Word → Word → Word → Word → State → State → Prop) : Prop :=
  HashThrough sig hash signature key fun ptr address array fresh _ out =>
    ∃ z call, PushedCommitment hash signature key ptr address array fresh out z ∧
      CheckedTrace permissions z call ∧ AtCompare hash signature key ptr address array call ∧
      (∃ t, Memcmp.Reply 20 call t) ∧
      ∀ t, Memcmp.Reply 20 call t →
        ∃ last, Removed hash signature key ptr address array t last ∧
          next ptr address array fresh out last

/-- For every legal pair of unlocking pushes, all comparison
replies return with the original signature and public key after
the linked releases of the commitment and its computed digest. -/
theorem afterOperands {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    OperandsThrough input.scriptSig.code.val hash signature.data key.data
      (fun _ _ _ _ _ _ => True) := by
  apply HashThrough.continueWith (compareCommitment seq pk size)
  rintro ptr address array fresh x out _ _ ⟨z, call, push, path, entry, valid, test⟩
  refine ⟨z, call, push, path, entry, valid, fun t reply => ?_⟩
  obtain ⟨u, tested, seen⟩ := test t reply
  obtain ⟨last, run⟩ := seen.remove size
  refine ⟨last, ⟨⟨u, tested, seen, run⟩, run.after seen, ?_⟩, trivial⟩
  rw [run.index, VerifySequencePool.unchanged tested, reply.2.1,
    VerifySequencePool.unchanged path, push.2.1]

/-- A continuation may use the actual pre-comparison history and
the reached releases, retaining universal quantification over every
permitted primitive and memcmp reply. -/
theorem OperandsThrough.extend
    {P Q : Word → Word → Word → Word → State → State → Prop}
    (h : OperandsThrough sig hash signature key P)
    (step : ∀ {ptr address array fresh out z call t last},
      Hashed signature key ptr address array fresh out →
      FromHandler sig hash signature key ptr address array fresh out →
      PushedCommitment hash signature key ptr address array fresh out z →
      CheckedTrace permissions z call → AtCompare hash signature key ptr address array call →
      Memcmp.Reply 20 call t → Removed hash signature key ptr address array t last →
      P ptr address array fresh out last → Q ptr address array fresh out last) :
    OperandsThrough sig hash signature key Q := by
  apply HashThrough.continueWith h
  rintro ptr address array fresh _ out done origin ⟨z, call, push, path, entry, valid, next⟩
  refine ⟨z, call, push, path, entry, valid, fun t reply => ?_⟩
  obtain ⟨last, run, earlier⟩ := next t reply
  exact ⟨last, run, step done origin push path entry reply run earlier⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
