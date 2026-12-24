import BtcLean.Impl.ISA.RV64.VerifyKeyHashInsert

/-!
  # The first insertion for a matching P2PKH spend on RV64

  The two original tokens supply the actual signature and its bound.
  The marker comes from the linked builder's comparison of the two pointers.

  Checked claims:
  * Every matching pair reaches the first insertion with the correct byte.
  * The fixture supplies a concrete witness at that call.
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

/-- Every permitted matching key pair reaches the same insertion routine
with the first byte of the signature encoding and the empty destination. -/
theorem reachSignatureInsert {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    CheckSigThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array s => ∃ t b z,
        AtSigCall hash signature.data key.data ptr address array s t ∧
        AtBuilder (keyHashScript hash) signature.data key.data ptr address array t b ∧
        AtInsert signature.data array b z) := by
  apply (reachSignatureBuilder seq pk size matchKey).extend
  rintro ptr address array s _ ⟨t, b, call, built⟩
  obtain ⟨z, inserted⟩ := built.insert (keyHashSmall size) (seq.bounds signature (by simp)).2
  exact ⟨t, b, z, call, built, inserted⟩

/-- The checked insertion is inhabited on every matching pair, including
signatures whose encodings will fail validation. -/
theorem existsSignatureInsert {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    ∃ ptr address array s t b z,
      AtSigCall hash signature.data key.data ptr address array s t ∧
      AtBuilder (keyHashScript hash) signature.data key.data ptr address array t b ∧
      AtInsert signature.data array b z :=
  (reachSignatureInsert seq pk size matchKey).witness

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
