import BtcLean.Impl.ISA.RV64.VerifyKeyHashHeaderWide

/-!
  # The complete RV64 signature push header

  The scriptSig can encode either of its original pushes in any
  supported form. Core chooses a new header from the measured length.

  Checked claims:
  * Every legal matching pair reaches a payload block with the exact header.
  * All required moves are checked at their linked call sites.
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

/-- Every matching key pair finishes the entire canonical signature header
in the inline script, at the actual payload entry for that length. -/
theorem reachSignatureHeader {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    CheckSigThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array s => ∃ t b z y u,
        AtSigCall hash signature.data key.data ptr address array s t ∧
        AtBuilder (keyHashScript hash) signature.data key.data ptr address array t b ∧
        AtInsert signature.data array b z ∧
        AtMarker (keyHashScript hash) signature.data key.data ptr address array b z y ∧
        AtHeader (keyHashScript hash) signature.data array b y u) := by
  apply (reachSignatureMarker seq pk size matchKey).extend
  rintro ptr address array s _ ⟨t, b, z, y, call, built, inserted, marked⟩
  obtain ⟨u, head⟩ := marked.header inserted (keyHashSmall size) (seq.bounds signature (by simp)).2
  exact ⟨t, b, z, y, u, call, built, inserted, marked, head⟩

/-- Every matching pair has a concrete path through the header calls
regardless of the validity of the original signature. -/
theorem existsSignatureHeader {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    ∃ ptr address array s t b z y u,
      AtSigCall hash signature.data key.data ptr address array s t ∧
      AtBuilder (keyHashScript hash) signature.data key.data ptr address array t b ∧
      AtInsert signature.data array b z ∧
      AtMarker (keyHashScript hash) signature.data key.data ptr address array b z y ∧
      AtHeader (keyHashScript hash) signature.data array b y u :=
  (reachSignatureHeader seq pk size matchKey).witness

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
