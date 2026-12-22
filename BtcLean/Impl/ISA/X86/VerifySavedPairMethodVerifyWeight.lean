import BtcLean.Impl.ISA.X86.VerifySavedPairMethodVerified
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodKeyWeight

/-!
  # The selected input reaches its linked verifier return

  Read the actual signing digest passed to verification and
  follow the linked return to the checker. Distinguish its
  signature byte from the witness-adjusted Script verdict.

  Checked claims:
  * The services have replies and each history reaches the original checker.
  * The verifier byte and original witness condition agree with flagged Script.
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

open BtcLean.Impl.ISA.Core.SecpParse

variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {ls rs : List UInt8}

/-- For each admitted history of this input with a parsed key
and two supported fields, the linked verifier returns to the
checker. Its byte and the saved witness condition agree with Script. -/
theorem reachVerifier_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true)
    (good : Spend.HasKeyShape right.data) (parsed : Spend.keyParses right.data = true)
    (pair : Pair32 left.data.dropLast ls rs)
    (first : ls.head? ≠ some 0) (second : rs.head? ≠ some 0)
    (lo : natOfBytes ls < groupOrder) (hi : natOfBytes rs < groupOrder)
    (rep : Faithful encode sig) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    LoadedPair flags tx i input coin ∧
      ThroughCompare flags
        (flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
          input.scriptSig.code.val coin.output.scriptPubKey.code.val)
        input.scriptSig.code.val hash left.data right.data fun ptr address s target u =>
          ThroughDigest flags tx i coin hash left.data right.data ptr address size s target u
            fun method _ _ _ y =>
              returnedTest y = Script.scriptCheck .none coins i tx ∧
              ∃ k, ThroughVerifier flags tx i hash left.data right.data ls rs method encode sig
                s y k (fun z => verifierVerdict z = Script.scriptCheck flags coins i tx) := by
  intro supplied
  obtain ⟨loaded, path⟩ :=
    reachKeyParser_of_weight flags weight member ordered selected spent seq pk size same strict good
  refine ⟨loaded, path.extend ?_⟩
  intro ptr address s invoke result target invoked actual u _ _ _ through
  apply through.extend
  intro method t d r y ret reached
  obtain ⟨agrees, k, request⟩ := reached
  refine ⟨?_, k, ret.throughVerifier request size good parsed pair first second lo hi rep ?_⟩
  · exact Core.Legacy.Readback.resultTest_eq ordered selected spent seq pk size same good
      ret.decision.entry.reached.last ret.keyBytes ret.shorter ret.digest
  exact fun _ done => done.verdict.trans agrees

/-- The same input reaches the verification service with the exact
digest and returns to the original checker at +432. The low byte is
the independent signature test. With the saved witness condition it
gives the original flagged Script verdict. -/
theorem existsVerifier_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true)
    (good : Spend.HasKeyShape right.data) (parsed : Spend.keyParses right.data = true)
    (pair : Pair32 left.data.dropLast ls rs)
    (first : ls.head? ≠ some 0) (second : rs.head? ≠ some 0)
    (lo : natOfBytes ls < groupOrder) (hi : natOfBytes rs < groupOrder)
    (rep : Faithful encode sig) (w : LegacyScratch) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    LoadedPair flags tx i input coin ∧
      ∃ ptr address s target u method t d r y k z b out a c response,
        ReachedComparison flags
          (flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
            input.scriptSig.code.val coin.output.scriptPubKey.code.val)
          input.scriptSig.code.val hash left.data right.data ptr address s target u ∧
        left.data.getLast? = some method ∧
        DigestResult flags tx i coin hash left.data right.data ptr address method size w
          s target u t d r y ∧
        VerifiedTrace encode sig left.data right.data ls rs y k z (returnedTest y) ∧
        Normalized sig y b out a ∧ VerifyRequest y a c ∧ VerifyReply encode sig c response ∧
        c.pc = coreAMD64SecpVerifyBase ∧
        ShaReply.argument c.mem (c.regs 2) 32 =
          (Script.Sighash.legacy (Spend.keyHashCode hash left.data) tx i method.toUInt32).bytes ∧
        Returns permissions response (· = z) ∧
        MethodResult flags tx i hash left.data right.data method s y z ∧
        z.pc = coreAMD64CheckECDSASignatureBase + 432 ∧ z.regs 4 = checkerSP ∧
        (z.regs 0).truncate 8 = (if Script.scriptCheck .none coins i tx then 1 else 0) ∧
        CheckCaller flags left.data right.data s z.mem ∧
        readLE z.mem (checkerSP + 184) 8 = Eval.Consensus.argument flags ∧
        verifierVerdict z = Script.scriptCheck flags coins i tx := by
  intro supplied
  obtain ⟨loaded, path⟩ :=
    reachVerifier_of_weight flags weight member ordered selected spent seq pk size same strict
      good parsed pair first second lo hi rep
  obtain ⟨ptr, address, s, target, u, reached, through⟩ := path.reached
  obtain ⟨method, t, d, r, y, last, done, test, k, verifier⟩ := through.reached w
  obtain ⟨z, b, out, a, c, response, trace, norm, call, reply, ret, digest, ok, verdict⟩ :=
    verifier.reached
  refine ⟨loaded, ptr, address, s, target, u, method, t, d, r, y, k, z, b, out, a, c, response,
    reached, last, done, trace, norm, call, reply, call.1.text.1, digest, ret, ok,
    ok.result.site.1, ok.result.site.2, ?_, ok.caller, ok.saved, verdict⟩
  rw [ok.result.result, test]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
