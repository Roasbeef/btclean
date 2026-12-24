import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxMalformed
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeRejection
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubWitness

/-!
  # Malformed signatures at both RV64 signing returns

  Checked claims:
  * A failed key or malformed lax signature yields the false clear-flags public result.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

open Core.Legacy (caller)
open LegacyWriter LegacyWriter.Modes
open BtcLean.Script.Sighash (isSingle)

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {token key : Script.Token}
  {hash : List UInt8} {coins : List Coin} {b : BtcLean.Block} {method : UInt8}

/-- For ordinary signing, a malformed body or unrecognized SEC1 point
forces a zero verifier bit through the actual digest and public caller. -/
theorem rejectRegular_of_weight (encode : Point → Vector UInt8 64)
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (bad : Spend.keyParses key.data = false ∨ Der.parseLax token.data.dropLast = none) :
    Script.scriptCheck .none coins i tx = false ∧
      Rejects encode tx i input coin hash token key method
        (Script.scriptCheck .none coins i tx) := by
  let _ := caller tx i coin
  have failed : Spend.keyParses key.data = false ∨
      Spend.signatureParses token.data.dropLast = false :=
    bad.imp_right fun failed => by simp [Spend.signatureParses, failed]
  have verdict := Spend.scriptCheck_failedParse ordered selected spent seq pk size failed
  have run := reachLegacy_of_weight weight member ordered selected spent seq pk size
    same shape last regular
  refine ⟨verdict, seq, size, ?_⟩
  rw [verdict] at run ⊢
  apply run.extend
  intro _ _ _ _ _ _ entry x _ _ post test
  refine ⟨test, ?_⟩
  intro ptr address array s t w history
  obtain ⟨a, b, checker, grant, copy, call⟩ := history.path
  obtain ⟨pos, bound⟩ := seq.bounds token (by simp)
  have start := post.resume call size shape bound
  refine ⟨rejectParse start.after encode size shape bound bad, ?_⟩
  intro v p y parsed back
  obtain ⟨u, z, release, ret, result⟩ := finishChecker parsed checker grant copy call
    post start size pos bound back.pc back.restored back.frame false back.result
  obtain ⟨final, exit⟩ := result.publicExit size history.headersAt history.space
  exact ⟨final, u, z, release, ret, result, exit⟩

/-- A missing SINGLE output uses the selected exceptional digest and
returns the same failure on a malformed body or a failed key parse. -/
theorem rejectSingle_of_weight (encode : Point → Vector UInt8 64)
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32) (missing : tx.body.outputs.val.length ≤ i)
    (bad : Spend.keyParses key.data = false ∨ Der.parseLax token.data.dropLast = none) :
    Script.scriptCheck .none coins i tx = false ∧
      RejectsSingle encode tx i input coin hash token key method
        (Script.scriptCheck .none coins i tx) := by
  let _ := caller tx i coin
  have failed : Spend.keyParses key.data = false ∨
      Spend.signatureParses token.data.dropLast = false :=
    bad.imp_right fun failed => by simp [Spend.signatureParses, failed]
  have verdict := Spend.scriptCheck_failedParse ordered selected spent seq pk size failed
  have reached := reachSingle_of_weight weight member ordered selected spent seq pk size same
    shape last single missing
  refine ⟨verdict, ?_⟩
  rw [verdict] at reached ⊢
  unfold RejectsSingle
  dsimp only
  unfold CheckSigThrough at reached ⊢
  apply OperandsThrough.extend reached
  rintro ptr address array fresh out z cmp after prior _ origin _ _ _ _ _
    ⟨d, e, s, test, pass, path, entry, t, w, a, b, c, x, byte, checker, grant, copy, call,
      run, post, start, expected⟩
  obtain ⟨pos, bound⟩ := seq.bounds token (by simp)
  have arr := (origin.reuse bound (seq.bounds key (by simp)).2).1
  exact ⟨d, e, s, test, pass, path, entry, t, w, x,
    ⟨a, b, c, byte, checker, grant, copy, call, run, post, start, expected⟩,
    rejectParse start.after encode size shape bound bad,
    checker.rejectedAfter grant copy call post start size pos bound arr⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
