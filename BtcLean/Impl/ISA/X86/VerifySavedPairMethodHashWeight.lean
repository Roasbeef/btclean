import BtcLean.Impl.ISA.X86.VerifySavedPairMethodHashAgreement
import BtcLean.Impl.ISA.X86.VerifySavedPairPrefix
import BtcLean.Impl.ISA.X86.VerifySavedPairWeight

/-!
  # From the loaded flagged P2PKH caller to SignatureHash

  A matching commitment, a supported key shape and the selected DER
  rule lead to the signature request. We keep the states from the same
  comparison and read the expected verdict from the callee's arguments.
  The linked hash, signature check and public return remain separate proofs.

  Checked claims:
  * Every admitted comparison reaches the request for the selected transaction.
  * One path from the loaded image reaches the same hash call and expected verdict.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {hash : List UInt8}

open BtcLean.Secp256k1
open Core.Legacy (image)

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {block : BtcLean.Block}
  {coins : List Coin} {left right : Script.Token}

/-- For each admitted comparison the loaded checker reaches the
selected input's SignatureHash call. The expected verdict at that
entry is Script's verdict with the original consensus flags. -/
theorem reachMethodHash_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true)
    (good : Spend.HasKeyShape right.data) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    LoadedPair flags tx i input coin ∧
      ThroughCompare flags
        (flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
          input.scriptSig.code.val coin.output.scriptPubKey.code.val)
        input.scriptSig.code.val hash left.data right.data fun ptr address s target u =>
          ∃ method t,
            SelectedHash flags tx i coin hash left.data right.data ptr address method
              s target u t ∧
            expectedMethodVerdict t = Script.scriptCheck flags coins i tx := by
  intro supplied
  refine ⟨loadedPair_of_weight flags weight member selected seq pk size, ?_⟩
  apply (reachMethodHash (image tx.body i coin) (tx.inputWitness i).isEmpty flags
    seq pk size same strict good).extend
  intro ptr address s call result target invoked out u _ _ _ reached
  obtain ⟨method, t, path⟩ := reached
  have request := MethodHash.select (tx := tx) (i := i) (coin := coin)
    path (Spend.TxLimits.of_weight weight member) selected size (seq.bounds left (by simp)).2 good
  exact ⟨method, t, request, request.agrees weight member ordered selected spent seq pk
    size same strict good⟩

/-- One execution from the loaded caller reaches SignatureHash on
the selected input through the same comparison states. Its method is
the final signature byte. The expected verdict at entry equals Script. -/
theorem existsSignatureHash_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true)
    (good : Spend.HasKeyShape right.data) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    LoadedPair flags tx i input coin ∧
      ∃ ptr address s target u method t,
        ReachedComparison flags
          (flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
            input.scriptSig.code.val coin.output.scriptPubKey.code.val)
          input.scriptSig.code.val hash left.data right.data ptr address s target u ∧
        SelectedHash flags tx i coin hash left.data right.data ptr address method s target u t ∧
        t.pc = coreAMD64SignatureHashBase ∧ left.data.getLast? = some method ∧
        expectedMethodVerdict t = Script.scriptCheck flags coins i tx := by
  intro supplied
  obtain ⟨loaded, path⟩ :=
    reachMethodHash_of_weight flags weight member ordered selected spent seq pk size same
      strict good
  obtain ⟨ptr, address, s, target, u, reached, method, t, request, agrees⟩ := path.reached
  exact ⟨loaded, ptr, address, s, target, u, method, t, reached,
    request, request.pc, request.reached.last, agrees⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
