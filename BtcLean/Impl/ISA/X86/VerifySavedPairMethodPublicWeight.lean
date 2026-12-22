import BtcLean.Impl.ISA.X86.VerifySavedPairMethodPublic
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodVerifyWeight

/-!
  # The selected P2PKH input returns from VerifyScript

  Follow each admitted comparison, digest and parser history through
  its actual checker return. The public entry condition requires P2SH
  when witness enforcement is enabled.

  Checked claims:
  * Both checker outcomes reach the original public RET through the two stacks.
  * The selected digest, AL result, RAX verdict and exact status share one execution.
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

/-- Every admitted reply history for this selected input reaches
the public return. The original flags and witness determine the final
Script verdict after the checker reports the clear-flags result. -/
theorem reachVerifiedReturn_of_weight (flags : Script.Flags)
    (valid : flags.witness = true → flags.p2sh = true)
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
                s y k fun z => verifierVerdict z = Script.scriptCheck flags coins i tx ∧
                  ∃ out, VerifiedReturn flags hash left.data right.data ptr address s target u
                    z out (Script.scriptCheck .none coins i tx)
                    (Script.scriptCheck flags coins i tx) := by
  intro supplied
  obtain ⟨loaded, path⟩ :=
    reachVerifier_of_weight flags weight member ordered selected spent seq pk size same strict
      good parsed pair first second lo hi rep
  have rule := Spend.scriptCheck_keyHashFlags flags ordered selected spent seq pk size
  have der : (!flags.derSig || Der.isStrict left.data.dropLast) = true := by
    cases bit : flags.derSig
    · rfl
    rw [strict bit]
    rfl
  rw [der, Bool.and_true] at rule
  refine ⟨loaded, path.extend ?_⟩
  intro ptr address s call result target invoked out u compare _ _ through
  obtain ⟨_, _, _, _, _, equal⟩ := compare.prior.1
  apply through.extend
  intro method t d r y ret reached
  obtain ⟨test, k, verifier⟩ := reached
  refine ⟨test, k, verifier.request, verifier.parser, verifier.check, verifier.digest, ?_⟩
  intro z returned
  obtain ⟨caller, verdict⟩ := verifier.resume z returned
  obtain ⟨final, publicRet⟩ :=
    ret.publicReturn returned size (seq.bounds left (by simp)).2 good valid equal
  rw [test, ← rule] at publicRet
  exact ⟨caller, verdict, final, publicRet⟩

/-- For each scratch choice the digest at verification, the checker
byte and the public return all belong to one reachable execution.
The caller gets the original Script decision and the exact status. -/
theorem existsVerifiedReturn_of_weight (flags : Script.Flags)
    (valid : flags.witness = true → flags.p2sh = true)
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
      ∃ ptr address s target u method t d r y k z b out a c response final,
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
        verifierVerdict z = Script.scriptCheck flags coins i tx ∧
        VerifiedReturn flags hash left.data right.data ptr address s target u z final
          (Script.scriptCheck .none coins i tx) (Script.scriptCheck flags coins i tx) ∧
        final.pc = 0x5000 ∧ final.fsBase = 0x6000 ∧
        GetOp.Restored (flagRegisters flags) final.regs ∧
        final.regs 0 = Verify.answer (Script.scriptCheck flags coins i tx) ∧
        (readLE final.mem (flagRegisters flags 9) 4).truncate 32 =
          (pushStatus (Script.scriptCheck .none coins i tx)
            (Script.scriptCheck flags coins i tx)).truncate 32 := by
  intro supplied
  obtain ⟨loaded, path⟩ :=
    reachVerifiedReturn_of_weight flags valid weight member ordered selected spent seq pk size
      same strict good parsed pair first second lo hi rep
  obtain ⟨ptr, address, s, target, u, reached, through⟩ := path.reached
  obtain ⟨method, t, d, r, y, last, done, test, k, verifier⟩ := through.reached w
  obtain ⟨z, b, out, a, c, response, trace, norm, call, reply, ret, digest, ok,
      verdict, final, publicRet⟩ :=
    verifier.reached
  refine ⟨loaded, ptr, address, s, target, u, method, t, d, r, y, k, z, b, out, a, c, response,
    final, reached, last, done, trace, norm, call, reply, call.1.text.1, digest, ret, ok,
    ok.result.site.1, ok.result.site.2, ?_, ok.caller, ok.saved, verdict, publicRet,
    publicRet.result⟩
  rw [ok.result.result, test]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
