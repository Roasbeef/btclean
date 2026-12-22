import BtcLean.Impl.ISA.X86.VerifySavedPairMethodLaxWeight

/-!
  # From a successful lax parse to the public return

  Use the original shortened signature to obtain its two measured
  fields. A service reply can still return false for those fields.

  Checked claims:
  * Every successful lax parse reaches the flagged public Script decision.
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
  {r s : Nat}

/-- A successful lax parse supplies all measured fields without
assuming their lengths, padding or values. The public RAX and status
come from that same parse and its original signing digest. -/
theorem existsParsedReturn_of_weight (flags : Script.Flags)
    (valid : flags.witness = true → flags.p2sh = true)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true)
    (good : Spend.HasKeyShape right.data) (parsed : Spend.keyParses right.data = true)
    (body : Der.parseLax left.data.dropLast = some (r, s))
    (rep : Faithful encode sig) (w : LegacyScratch) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    LoadedPair flags tx i input coin ∧
      ∃ ls rs padL padR ptr address origin target u method t d ret y k z final,
        LaxFields left.data.dropLast ls rs padL padR ∧
        ReachedComparison flags
          (flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
            input.scriptSig.code.val coin.output.scriptPubKey.code.val)
          input.scriptSig.code.val hash left.data right.data ptr address origin target u ∧
        left.data.getLast? = some method ∧
        DigestResult flags tx i coin hash left.data right.data ptr address method size w
          origin target u t d ret y ∧
        LaxTrace encode sig left.data right.data ls rs y k z (returnedTest y) ∧
        MethodResult flags tx i hash left.data right.data method origin y z ∧
        VerifiedReturn flags hash left.data right.data ptr address origin target u z final
          (Script.scriptCheck .none coins i tx) (Script.scriptCheck flags coins i tx) ∧
        final.pc = 0x5000 ∧ final.fsBase = 0x6000 ∧
        GetOp.Restored (flagRegisters flags) final.regs ∧
        final.regs 0 = Verify.answer (Script.scriptCheck flags coins i tx) ∧
        (readLE final.mem (flagRegisters flags 9) 4).truncate 32 =
          (pushStatus (Script.scriptCheck .none coins i tx)
            (Script.scriptCheck flags coins i tx)).truncate 32 := by
  intro supplied
  obtain ⟨ls, rs, padL, padR, pair⟩ := laxFields_of_parse body
  obtain ⟨loaded, ptr, address, origin, target, u, method, t, d, ret, y, k, z, _, _, _, _, _,
      final, reached, last, done, trace, _, _, _, _, _, _, result, _, _, _, _, _, _,
      publicRet, answer⟩ :=
    existsLaxReturn_of_weight flags valid weight member ordered selected spent seq pk size same
      strict good parsed pair rep w
  exact ⟨loaded, ls, rs, padL, padR, ptr, address, origin, target, u, method, t, d, ret, y,
    k, z, final, pair, reached, last, done, trace, result, publicRet, answer⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
