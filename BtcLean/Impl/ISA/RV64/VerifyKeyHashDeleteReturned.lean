import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteResult

/-!
  # Signature preparation after RV64 FindAndDelete

  The full route from VerifyScript to the deletion return includes
  the original two pushes, the checked hash comparison, the exact
  signature encoding, the complete deletion scan and the actual return.

  Checked claims:
  * reachDeleted reaches the caller with the independent script and count.
  * existsDeleted exhibits the path for every matching two-push spend.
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

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}


variable [supplied : Core.CallerMemory (BitVec 64)]

/-- On every matching key the linked deletion call returns to the
signature helper with the independent script, exact match count and
preserved caller state outside the output and private frame. -/
theorem reachDeleted {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    CheckSigThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array s => ∃ data t b out a back,
        BuiltPush hash signature.data key.data ptr address array data s t b out ∧
        AtDelete array out a ∧ Deleted hash signature.data a back) := by
  apply (reachDeleteScan seq pk size matchKey).extend
  rintro ptr address array s _ ⟨data, t, b, out, a, last, h, call, scan⟩
  have bound := (seq.bounds signature (by simp)).2
  obtain ⟨ready, result⟩ := scan.ready size bound
  obtain ⟨back, done⟩ := result.returned call size (h.inputs call bound).guard
  exact ⟨data, t, b, out, a, back, h, call, done⟩

/-- A concrete checked path ending at the actual deletion return
exists for every matching signature and key pair. -/
theorem existsDeleted {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    ∃ ptr address array s data t b out a back,
      BuiltPush hash signature.data key.data ptr address array data s t b out ∧
      AtDelete array out a ∧ Deleted hash signature.data a back :=
  (reachDeleted seq pk size matchKey).witness

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
