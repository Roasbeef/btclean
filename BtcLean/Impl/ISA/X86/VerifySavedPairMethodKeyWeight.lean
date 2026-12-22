import BtcLean.Impl.ISA.X86.VerifySavedPairMethodKeyRequest
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodDigestWeight

/-!
  # Both key parser branches for the selected matching input

  Follow the installed verifier and its actual parser operands.
  Separate a zero return to the checker from a successful parse.
  The latter starts the linked DER routine.

  Checked claims:
  * Every admitted writer and SEC1 reply retains this input and its signing digest.
  * The parse result selects the real verifier return or the linked DER entry.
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

/-- For each admitted comparison, writer choice and first reply,
the matching input reaches a key request. Its expected verification
test agrees with Script for the original input. -/
theorem reachKeyParser_of_weight (flags : Script.Flags)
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
            fun method _ _ _ y =>
              expectedDigestVerdict y = Script.scriptCheck flags coins i tx ∧
              ∃ k, MethodKeyRequest flags tx i hash left.data right.data method s y k := by
  intro supplied
  obtain ⟨loaded, path⟩ :=
    reachDigest_of_weight flags weight member ordered selected spent seq pk size same strict good
  refine ⟨loaded, path.extend ?_⟩
  intro ptr address s invoke result target invoked actual u _ _ _ through
  apply through.extend
  intro method t d r y ret agrees
  exact ⟨agrees, ret.keyRequest size (seq.bounds left (by simp)).2 good⟩

/-- The selected input reaches the actual key parser with the
independent digest still live. A failed parse returns zero to the
checker and implies rejection in Script. Success hands the shortened
signature to the linked DER routine. -/
theorem existsKeyParser_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true)
    (good : Spend.HasKeyShape right.data) (w : LegacyScratch)
    (encode : Point → Vector UInt8 64) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    LoadedPair flags tx i input coin ∧
      ∃ ptr address s target u method t d r y k b,
        ReachedComparison flags
          (flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
            input.scriptSig.code.val coin.output.scriptPubKey.code.val)
          input.scriptSig.code.val hash left.data right.data ptr address s target u ∧
        left.data.getLast? = some method ∧
        DigestResult flags tx i coin hash left.data right.data ptr address method size w
          s target u t d r y ∧
        expectedDigestVerdict y = Script.scriptCheck flags coins i tx ∧
        MethodKeyRequest flags tx i hash left.data right.data method s y k ∧
        k.pc = coreAMD64SecpPubKeyParseBase ∧
        ShaReply.argument k.mem (k.regs 2) (k.regs 1) = right.data ∧
        ShaReply.argument k.mem (k.regs 5) 32 =
          (Script.Sighash.legacy (Spend.keyHashCode hash left.data) tx i method.toUInt32).bytes ∧
        CheckCaller flags left.data right.data s k.mem ∧
        readLE k.mem (checkerSP + 184) 8 = Eval.Consensus.argument flags ∧
        MethodKeyReply flags tx i hash left.data right.data method encode s y k b ∧
        b.pc = coreAMD64PubKeyVerifyBase + 138 ∧
        if Spend.keyParses right.data then
          ∃ e, AtDerEntry left.data y b e ∧ e.pc = coreAMD64ParseDerLaxBase ∧
            ShaReply.argument e.mem (e.regs 6) (e.regs 2) = left.data.dropLast ∧
            CheckCaller flags left.data right.data s e.mem
        else
          Script.scriptCheck flags coins i tx = false ∧
          ∃ z, Returns permissions b (· = z) ∧ z.pc = coreAMD64CheckECDSASignatureBase + 432 ∧
            z.regs 0 = 0 ∧ CheckCaller flags left.data right.data s z.mem := by
  intro supplied
  obtain ⟨loaded, path⟩ :=
    reachKeyParser_of_weight flags weight member ordered selected spent seq pk size same strict good
  obtain ⟨ptr, address, s, target, u, reached, through⟩ := path.reached
  obtain ⟨method, t, d, r, y, last, done, agrees, k, request⟩ := through.reached w
  obtain ⟨⟨b, reply⟩, all⟩ := request.replies encode
  have answer := all b reply
  refine ⟨loaded, ptr, address, s, target, u, method, t, d, r, y, k, b, reached, last, done,
    agrees, request, request.call.request.1.pc, request.keyBytes, request.digest, request.caller,
    request.saved, answer, answer.test.pc, ?_⟩
  have next := answer.next
  split
  · rename_i parsed
    rw [ite_eq_left parsed] at next
    obtain ⟨e, entry, _, data, keep, _⟩ := next
    exact ⟨e, entry, entry.pc, data, keep⟩
  rename_i failed
  rw [ite_eq_right failed] at next
  obtain ⟨no, z, ret, exit, keep, _⟩ := next
  exact ⟨agrees.symm.trans no, z, ret, exit.site.1, exit.result, keep⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
