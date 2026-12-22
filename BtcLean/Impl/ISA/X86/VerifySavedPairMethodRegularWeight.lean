import BtcLean.Impl.ISA.X86.VerifySavedPairMethodRegular
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodCountWeight

/-!
  # The flagged regular digest from the loaded x86-64 caller

  Retain the original comparison and every serializer reply while
  following the selected transaction through the digest return.
  The verifier's expected test uses the restored checker operands.
  The signature verifier still has to execute.

  Checked claims:
  * Every admitted service choice returns the selected regular digest.
  * One path connects the loaded comparison, buffered preimage and actual return bytes.
  * The expected signature and witness checks agree with Script.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {hash : List UInt8}

open BtcLean.Secp256k1
open Core.Legacy (image)

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {block : BtcLean.Block}
  {coins : List Coin} {left right : Script.Token}

variable {method : UInt8}

/-- Every admitted comparison and first writer response on a regular
method reaches the checker with the selected digest. The expected
test at the return agrees with Script for the original flags. -/
theorem reachMethodRegular_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true)
    (good : Spend.HasKeyShape right.data) (last : left.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    LoadedPair flags tx i input coin ∧
      ThroughCompare flags
        (flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
          input.scriptSig.code.val coin.output.scriptPubKey.code.val)
        input.scriptSig.code.val hash left.data right.data fun ptr address s target u =>
          ∃ t d ctor back call,
            MethodDecision flags tx i coin hash left.data right.data ptr address method
              s target u t d ∧
            ModeVersion method d ctor back call ∧
            ∀ w : LegacyScratch, (∃ v, writeReply w.version call = some v) ∧
              ∀ v, writeReply w.version call = some v → ∃ message r y,
                MethodRegular flags tx i coin hash left.data right.data ptr address method
                  size w s target u t d ctor back call v message r y ∧
                expectedDigestVerdict y = Script.scriptCheck flags coins i tx := by
  intro supplied
  obtain ⟨loaded, path⟩ :=
    reachMethodCount_of_weight flags weight member ordered selected spent seq pk size same
      strict good last regular
  have bound := (seq.bounds left (by simp)).2
  refine ⟨loaded, path.extend ?_⟩
  intro ptr address s invoke result target invoked actual u _ _ _ reached
  obtain ⟨t, d, ctor, back, call, decision, entered, _, all⟩ := reached
  refine ⟨t, d, ctor, back, call, decision, entered, ?_⟩
  intro w
  obtain ⟨existsReply, after⟩ := all w.version
  refine ⟨existsReply, ?_⟩
  intro v reply
  obtain ⟨version, more⟩ := after v reply
  obtain ⟨start, out, count, src, _⟩ := more (w.inputCount 0) (w.inputCount 1)
  obtain ⟨message, written⟩ := version.serialize (w := w) count src size bound regular
  obtain ⟨r, y, done⟩ := written.finish bound good regular
  exact ⟨message, r, y, done, done.resume.agrees weight member ordered selected spent
    seq pk size same strict good⟩

/-- Any service choices give one execution from the selected caller
through the original comparison, complete signing preimage and checked
hash epilogue. The checker sees the independent digest and original
caller, and its expected test agrees with the selected Script input. -/
theorem existsMethodRegular_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true)
    (good : Spend.HasKeyShape right.data) (last : left.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (w : LegacyScratch) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    LoadedPair flags tx i input coin ∧
      ∃ ptr address s target u t d ctor back call v message r y,
        ReachedComparison flags
          (flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
            input.scriptSig.code.val coin.output.scriptPubKey.code.val)
          input.scriptSig.code.val hash left.data right.data ptr address s target u ∧
        MethodRegular flags tx i coin hash left.data right.data ptr address method
          size w s target u t d ctor back call v message r y ∧
        message.pc = coreAMD64SignatureHashBase + 1045 ∧
        Core.Sha.Buffered message.mem writerContext
          (Script.Sighash.legacyPreimage (Spend.keyHashCode hash left.data) tx.body i
            method.toUInt32) ∧
        CheckCaller flags left.data right.data s message.mem ∧
        y.pc = coreAMD64CheckECDSASignatureBase + 393 ∧
        ShaReply.argument y.mem (y.regs 0) 32 =
          (Script.Sighash.legacy (Spend.keyHashCode hash left.data) tx i method.toUInt32).bytes ∧
        CheckCaller flags left.data right.data s y.mem ∧
        Core.Legacy.BodyAt y.mem tx.body ∧
        expectedDigestVerdict y = Script.scriptCheck flags coins i tx := by
  intro supplied
  obtain ⟨loaded, path⟩ :=
    reachMethodRegular_of_weight flags weight member ordered selected spent seq pk size same
      strict good last regular
  obtain ⟨ptr, address, s, target, u, reached, t, d, ctor, back, call, _, _, all⟩ :=
    path.reached
  obtain ⟨⟨v, reply⟩, after⟩ := all w
  obtain ⟨message, r, y, done, agrees⟩ := after v reply
  obtain ⟨site, buffered⟩ := done.written.preimage
  exact ⟨loaded, ptr, address, s, target, u, t, d, ctor, back, call, v, message, r, y,
    reached, done, site, buffered, (done.written.caller good).1, done.resume.checker.1,
    done.resume.digest, done.resume.caller, done.fields.2, agrees⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
