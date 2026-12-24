import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteLoop

/-!
  # The actual first legacy signature comparison on RV64

  The locking script remains in the first local object and the full
  signature push in the second. Both have to come from the same spend.

  Checked claims:
  * All matching two-push spends enter the checked deletion loop before comparison.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Every matching pair reaches the first iteration of the deletion
loop with the two scripts, an empty result and both cursors at zero. -/
theorem reachDeleteLoop {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    CheckSigThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array s => ∃ data t b out a loop,
        BuiltPush hash signature.data key.data ptr address array data s t b out ∧
        AtDelete array out a ∧ CheckedTrace permissions a loop ∧
        Framed a.mem loop.mem deleteScratch 336 ∧
        DeleteLoop hash signature.data [] data a.regs 0 0 0 loop) := by
  apply (reachSignaturePush seq pk size matchKey).extend
  rintro ptr address array s _ ⟨data, t, b, out, h⟩
  obtain ⟨a, call⟩ := h.invoke (keyHashSmall size)
  obtain ⟨loop, trace, frame, start⟩ :=
    call.begin (h.inputs call (seq.bounds signature (by simp)).2) size
  exact ⟨data, t, b, out, a, loop, h, call, trace, frame, start⟩

/-- The installed interpreter admits a concrete checked path from
the signature handler to the initialized deletion loop. -/
theorem existsDeleteLoop {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    ∃ ptr address array s data t b out a loop,
      BuiltPush hash signature.data key.data ptr address array data s t b out ∧
      AtDelete array out a ∧ CheckedTrace permissions a loop ∧
      Framed a.mem loop.mem deleteScratch 336 ∧
      DeleteLoop hash signature.data [] data a.regs 0 0 0 loop :=
  (reachDeleteLoop seq pk size matchKey).witness

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
