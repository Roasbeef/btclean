import BtcLean.Impl.ISA.X86.VerifySavedPairMethodThrough

/-!
  # All signing methods at the original flagged checker

  Read the method from the nonempty signature. The same caller
  and comparison lead to a checked hash return for every admitted
  method and every service choice.

  Checked claims:
  * The original signature byte selects the short or regular path.
  * The 32 returned bytes, flagged caller and expected verdict refer to the same input.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.Btcd.RiscV (readLE)

set_option maxRecDepth 65536

variable {hash : List UInt8}

open BtcLean.Secp256k1
open Core.Legacy (image)

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {block : BtcLean.Block}
  {coins : List Coin} {left right : Script.Token}

/-- All admitted comparisons, writer choices and first replies on
the supported matching input lead to the selected digest return.
The expected verification test there agrees with Script. -/
theorem reachDigest_of_weight (flags : Script.Flags)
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
          ThroughDigest flags tx i coin hash left.data right.data ptr address size s target u
            fun _ _ _ _ y => expectedDigestVerdict y = Script.scriptCheck flags coins i tx := by
  intro supplied
  have pos := (seq.bounds left (by simp)).1
  let method := left.data[left.data.length - 1]'(by omega)
  have last : left.data.getLast? = some method := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  by_cases short : Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i
  · obtain ⟨loaded, path⟩ :=
      reachMethodOne_of_weight flags weight member ordered selected spent seq pk size same
        strict good last short.1 short.2
    refine ⟨loaded, path.extend ?_⟩
    intro ptr address s invoke result target invoked actual u _ _ _ reached
    obtain ⟨t, d, y, ret, agrees⟩ := reached
    refine ⟨method, t, d, last, ret.decision, ?_⟩
    rw [ite_eq_left short]
    exact ⟨y, ret, agrees⟩
  obtain ⟨loaded, path⟩ :=
    reachMethodRegular_of_weight flags weight member ordered selected spent seq pk size same
      strict good last short
  refine ⟨loaded, path.extend ?_⟩
  intro ptr address s invoke result target invoked actual u _ _ _ reached
  obtain ⟨t, d, ctor, back, call, decision, entered, all⟩ := reached
  refine ⟨method, t, d, last, decision, ?_⟩
  rw [ite_eq_right short]
  exact ⟨ctor, back, call, entered, all⟩

/-- For any service choices the selected matching input reaches its
actual hash return without a method hypothesis. The digest, registers
and saved caller at that return all belong to the original input. -/
theorem existsDigest_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true)
    (good : Spend.HasKeyShape right.data) (w : LegacyScratch) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    LoadedPair flags tx i input coin ∧
      ∃ ptr address s target u method t d r y,
        ReachedComparison flags
          (flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
            input.scriptSig.code.val coin.output.scriptPubKey.code.val)
          input.scriptSig.code.val hash left.data right.data ptr address s target u ∧
        left.data.getLast? = some method ∧
        DigestResult flags tx i coin hash left.data right.data ptr address method size w
          s target u t d r y ∧
        y.pc = coreAMD64CheckECDSASignatureBase + 393 ∧
        ShaReply.argument y.mem (y.regs 0) 32 =
          (Script.Sighash.legacy (Spend.keyHashCode hash left.data) tx i method.toUInt32).bytes ∧
        CheckCaller flags left.data right.data s y.mem ∧
        readLE y.mem (checkerSP + 184) 8 = Eval.Consensus.argument flags ∧
        expectedDigestVerdict y = Script.scriptCheck flags coins i tx := by
  intro supplied
  obtain ⟨loaded, path⟩ :=
    reachDigest_of_weight flags weight member ordered selected spent seq pk size same strict good
  obtain ⟨ptr, address, s, target, u, reached, through⟩ := path.reached
  obtain ⟨method, t, d, r, y, last, done, agrees⟩ := through.reached w
  exact ⟨loaded, ptr, address, s, target, u, method, t, d, r, y, reached, last, done,
    done.returned.checker.1, done.returned.digest, done.returned.caller,
    done.returned.saved.1, agrees⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
