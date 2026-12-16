import BtcLean.Impl.ISA.X86.VerifyUnlockSecpTrace
import BtcLean.Impl.ISA.X86.VerifyUnlockDerSigned

/-!
  # The x86-64 checker receives the signed Script verdict

  The same selected transaction, input and spent coin anchor both
  the linked verification and the independent Script computation.
  The next operation is the checker's signature-copy cleanup.

  Checked claims:
  * Every permitted response at each of five services yields the expected byte.
  * The signed SINGLE example reaches the checker with AL equal to one.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)
open Core.SequencePool (payload)
open Eval.PubKey
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key left right : List UInt8} {m heap : Memory}
  {y k b e w q s t : State}
variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {u out z a c d : State} {code : Nat} {output : List UInt8}


variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {coins : List Coin}
  {method : UInt8} {block : BtcLean.Block} {sigToken keyToken : Script.Token}

/-- Every admitted response sequence leads back to the original checker
with the independent Script verdict in AL, and a joint trace exists. -/
theorem reachVerifiedPair_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (orderedCoins : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sigToken, keyToken])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 keyToken.data = hash)
    (good : Spend.HasKeyShape keyToken.data) (parsed : Spend.keyParses keyToken.data = true)
    (last : sigToken.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32)
    (missing : tx.body.outputs.val.length ≤ i)
    (pair : Pair32 sigToken.data.dropLast left right)
    (first : left.head? ≠ some 0) (second : right.head? ≠ some 0)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    letI := Core.Legacy.caller tx i coin
    ComparedThrough input.scriptSig.code.val hash sigToken.data keyToken.data
      (fun array ptr address _ target u => ∃ t d y k,
        LegacyHashReturn tx i coin hash sigToken.data keyToken.data ptr address array
          method target u t d y ∧
        PairChecked encode sig sigToken.data keyToken.data left right y k ∧
        AfterPair encode sig keyToken.data left right y (Script.scriptCheck .none coins i tx) ∧
        (∃ z, VerifiedTrace encode sig sigToken.data keyToken.data left right y k z
          (Script.scriptCheck .none coins i tx)) ∧
        returnedTest y = Script.scriptCheck .none coins i tx) := by
  let _ := Core.Legacy.caller tx i coin
  apply (reachParsedPair_of_weight rep weight member orderedCoins selected spent seq pk size
    same good parsed last single missing pair first second lo hi).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨t, d, y, k, route, ran, agreement⟩
  have suffix := route.afterPair rep size good pair
  rw [agreement] at suffix
  exact ⟨t, d, y, k, route, ran, suffix, ran.verified suffix, agreement⟩

open Spend.LegacyHashExample (signedSingle signedCoins signedSingle_fields
  signedSingle_fields32 signedSingle_accepts)

/-- The signed third input reaches the checker's +432 site with a
true byte and a restored stack. Its independent Script verdict is true. -/
theorem signedVerified (rep : Faithful encode sig) :
    let f := signedSingle
    ∃ left right array ptr address v x t d y k z,
      Pair32 f.signature.data.dropLast left right ∧
      LegacyHashReturn f.tx 2 f.coin f.hash f.signature.data f.key.data
        ptr address array 0x83 v x t d y ∧
      PairChecked encode sig f.signature.data f.key.data left right y k ∧
      AfterPair encode sig f.key.data left right y true ∧
      VerifiedTrace encode sig f.signature.data f.key.data left right y k z true ∧
      z.pc = coreAMD64CheckECDSASignatureBase + 432 ∧ z.regs 4 = checkerSP ∧
      (z.regs 0).truncate 8 = 1 ∧ Script.scriptCheck .none signedCoins 2 f.tx = true := by
  intro f
  let _ := Core.Legacy.caller f.tx 2 f.coin
  obtain ⟨parsed, last, single, missing⟩ := signedSingle_fields
  obtain ⟨a, c, pair, first, second, lo, hi⟩ := signedSingle_fields32
  obtain ⟨array, ptr, address, _, v, x, t, d, y, route⟩ :=
    (reachLegacySingle f.limits f.selected f.seq f.pk f.size f.same f.good
      last single missing).witness
  obtain ⟨k, all⟩ := route.parsePair f.size (f.seq.bounds f.signature (by simp)).2 f.good
    parsed.1 pair first second lo hi rep
  have spent : signedCoins[2]? = some f.coin := rfl
  have eq := route.agrees rfl f.selected spent f.seq f.pk f.size f.same f.good
  have suffix := route.afterPair rep f.size f.good pair
  rw [eq, signedSingle_accepts] at suffix
  obtain ⟨z, run⟩ := all.verified suffix
  exact ⟨a, c, array, ptr, address, v, x, t, d, y, k, z, pair, route, all, suffix, run,
    run.result.site.1, run.result.site.2, run.result.result, signedSingle_accepts⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
