import BtcLean.Impl.ISA.X86.VerifySavedPairMethodLaxReject
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodPublic
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodKeyWeight
import BtcLean.Impl.ISA.X86.VerifyUnlockAllRejection

/-!
  # The public caller after an unsuccessful parse

  The signature can fail at the SEC1 service or the linked lax
  parser. Either failure returns before normalization. Use the same
  checked false-item cleanup for every response.

  Checked claims:
  * Both failure paths return false with EVAL_FALSE and the actual caller.
  * A finite witness carries the real key or signature rejection to that RET.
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

/-- For every admitted service history a failed key or signature
parse reaches the public false result and status two. -/
theorem reachParseRejection_of_weight (flags : Script.Flags)
    (valid : flags.witness = true → flags.p2sh = true)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true)
    (good : Spend.HasKeyShape right.data)
    (bad : Spend.keyParses right.data = false ∨ Der.parseLax left.data.dropLast = none)
    (encode : Point → Vector UInt8 64) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    Script.scriptCheck .none coins i tx = false ∧ Script.scriptCheck flags coins i tx = false ∧
    LoadedPair flags tx i input coin ∧
      ThroughCompare flags
        (flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
          input.scriptSig.code.val coin.output.scriptPubKey.code.val)
        input.scriptSig.code.val hash left.data right.data fun ptr address s target u =>
          ThroughDigest flags tx i coin hash left.data right.data ptr address size s target u
            fun method _ _ _ y =>
              returnedTest y = false ∧
              ∃ k, MethodKeyRequest flags tx i hash left.data right.data method s y k ∧
                EmptyVerified encode left.data right.data y k ∧
                ∀ z, VerifyFailed y z →
                  MethodResult flags tx i hash left.data right.data method s y z ∧
                  verifierVerdict z = false ∧
                  ∃ out, VerifiedReturn flags hash left.data right.data ptr address s target u
                    z out false false := by
  intro supplied
  have clear := Spend.scriptCheck_failedParse ordered selected spent seq pk size
    (bad.imp_right fun parseFail => by rw [Spend.signatureParses, parseFail])
  have rejected := Spend.scriptCheck_keyHashFlags_reject flags ordered selected spent seq pk
    size clear
  obtain ⟨loaded, path⟩ :=
    reachKeyParser_of_weight flags weight member ordered selected spent seq pk size same strict good
  refine ⟨clear, rejected, loaded, path.extend ?_⟩
  intro ptr address s call result target invoked out u compare _ _ through
  obtain ⟨_, _, _, _, _, equal⟩ := compare.prior.1
  apply through.extend
  intro method t d r y ret reached
  obtain ⟨agrees, k, request⟩ := reached
  have test : returnedTest y = false :=
    (Core.Legacy.Readback.resultTest_eq ordered selected spent seq pk size same good
      ret.decision.entry.reached.last ret.keyBytes ret.shorter ret.digest).trans clear
  have limit := (seq.bounds left (by simp)).2
  refine ⟨test, k, request, ret.rejectParse request size limit bad encode, ?_⟩
  intro z failed
  have caller := ret.verifierResult (z := z) size (by rw [test]; exact failed.falseResult)
  obtain ⟨final, publicRet⟩ :=
    ret.publicReturn failed.falseResult size limit good valid equal
  exact ⟨caller, caller.verdict.trans (agrees.trans rejected), final, publicRet⟩

/-- A finite rejection starts at the selected parser request,
returns zero to the checker and restores the public caller with status two. -/
theorem existsParseRejection_of_weight (flags : Script.Flags)
    (valid : flags.witness = true → flags.p2sh = true)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true)
    (good : Spend.HasKeyShape right.data)
    (bad : Spend.keyParses right.data = false ∨ Der.parseLax left.data.dropLast = none)
    (encode : Point → Vector UInt8 64) (w : LegacyScratch) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    Script.scriptCheck .none coins i tx = false ∧ Script.scriptCheck flags coins i tx = false ∧
    LoadedPair flags tx i input coin ∧
      ∃ ptr address s target u method t d r y k b z final,
        ReachedComparison flags
          (flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
            input.scriptSig.code.val coin.output.scriptPubKey.code.val)
          input.scriptSig.code.val hash left.data right.data ptr address s target u ∧
        left.data.getLast? = some method ∧
        DigestResult flags tx i coin hash left.data right.data ptr address method size w
          s target u t d r y ∧
        returnedTest y = false ∧
        MethodKeyRequest flags tx i hash left.data right.data method s y k ∧
        EmptyReturn encode left.data right.data y k b z ∧
        MethodResult flags tx i hash left.data right.data method s y z ∧
        verifierVerdict z = false ∧
        VerifiedReturn flags hash left.data right.data ptr address s target u z final false false ∧
        final.pc = 0x5000 ∧ final.fsBase = 0x6000 ∧
        GetOp.Restored (flagRegisters flags) final.regs ∧ final.regs 0 = 0 ∧
        (readLE final.mem (flagRegisters flags 9) 4).truncate 32 = 2 := by
  intro supplied
  obtain ⟨clear, rejected, loaded, path⟩ :=
    reachParseRejection_of_weight flags valid weight member ordered selected spent seq pk size
      same strict good bad encode
  obtain ⟨ptr, address, s, target, u, reached, through⟩ := path.reached
  obtain ⟨method, t, d, r, y, last, done, test, k, request, failed, resume⟩ := through.reached w
  obtain ⟨b, z, parser⟩ := failed.witness
  obtain ⟨caller, verdict, final, publicRet⟩ := resume z parser.2.2.1
  exact ⟨clear, rejected, loaded, ptr, address, s, target, u, method, t, d, r, y, k, b, z,
    final, reached, last, done, test, request, parser, caller, verdict, publicRet,
    publicRet.result⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
