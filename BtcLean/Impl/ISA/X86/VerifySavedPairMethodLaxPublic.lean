import BtcLean.Impl.ISA.X86.VerifySavedPairMethodLaxReturn
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodLaxRejectWeight

/-!
  # Both parser outcomes return to the selected public caller

  The original signature supplies the hash method. The same digest
  and key call lead to a parser failure or a measured lax pair. The
  DERSIG gate precedes this part of the program.

  Checked claims:
  * No key or signature parse assumption is needed after the encoding gate.
  * The checker byte and public result both agree with their Script tests.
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

/-- The selected verifier uses the actual failure path for either
parser failure. Otherwise its measured fields supply the verification request. -/
def ParserHistory (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (signature key : List UInt8) (y k z : State) : Prop :=
  if Spend.keyParses key = false ∨ Der.parseLax signature.dropLast = none then
    returnedTest y = false ∧ ∃ b, EmptyReturn encode signature key y k b z
  else
    Spend.keyParses key = true ∧ ∃ ls rs padL padR,
      LaxFields signature.dropLast ls rs padL padR ∧
      LaxTrace encode sig signature key ls rs y k z (returnedTest y)

/-- For any selected pair passing the key shape, hash and encoding
checks, a single execution carries the actual digest and parser path
to the checker byte and the public RAX, status and restored registers. -/
theorem existsSignatureReturn_of_weight (flags : Script.Flags)
    (valid : flags.witness = true → flags.p2sh = true)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true)
    (good : Spend.HasKeyShape right.data)
    (rep : Faithful encode sig) (w : LegacyScratch) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    LoadedPair flags tx i input coin ∧
      ∃ ptr address origin target u method t d ret y k z final,
        ReachedComparison flags
          (flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
            input.scriptSig.code.val coin.output.scriptPubKey.code.val)
          input.scriptSig.code.val hash left.data right.data ptr address origin target u ∧
        left.data.getLast? = some method ∧
        DigestResult flags tx i coin hash left.data right.data ptr address method size w
          origin target u t d ret y ∧
        ParserHistory encode sig left.data right.data y k z ∧
        MethodResult flags tx i hash left.data right.data method origin y z ∧
        z.pc = coreAMD64CheckECDSASignatureBase + 432 ∧ z.regs 4 = checkerSP ∧
        (z.regs 0).truncate 8 = (if Script.scriptCheck .none coins i tx then 1 else 0) ∧
        VerifiedReturn flags hash left.data right.data ptr address origin target u z final
          (Script.scriptCheck .none coins i tx) (Script.scriptCheck flags coins i tx) ∧
        final.pc = 0x5000 ∧ final.fsBase = 0x6000 ∧
        GetOp.Restored (flagRegisters flags) final.regs ∧
        final.regs 0 = Verify.answer (Script.scriptCheck flags coins i tx) ∧
        (readLE final.mem (flagRegisters flags 9) 4).truncate 32 =
          (pushStatus (Script.scriptCheck .none coins i tx)
            (Script.scriptCheck flags coins i tx)).truncate 32 := by
  intro supplied
  by_cases bad : Spend.keyParses right.data = false ∨ Der.parseLax left.data.dropLast = none
  · obtain ⟨clear, rejected, loaded, ptr, address, origin, target, u, method, t, d, ret, y,
        k, b, z, final, reached, last, done, no, _, parser, result, _, publicRet, answer⟩ :=
      existsParseRejection_of_weight flags valid weight member ordered selected spent seq pk
        size same strict good bad encode w
    rw [clear, rejected]
    refine ⟨loaded, ptr, address, origin, target, u, method, t, d, ret, y, k, z, final,
      reached, last, done, ?_, result, result.result.site.1, result.result.site.2, ?_,
      publicRet, answer⟩
    · rw [ParserHistory, ite_eq_left bad]
      exact ⟨no, b, parser⟩
    rw [result.result.result, no]
  have parsed : Spend.keyParses right.data = true :=
    Bool.eq_true_of_not_eq_false (fun h => bad (.inl h))
  cases body : Der.parseLax left.data.dropLast with
  | none => exact False.elim (bad (.inr body))
  | some pair =>
    obtain ⟨x, value⟩ := pair
    obtain ⟨loaded, ls, rs, padL, padR, ptr, address, origin, target, u, method, t, d, ret,
        y, k, z, final, fields, reached, last, done, trace, result, publicRet, answer⟩ :=
      existsParsedReturn_of_weight flags valid weight member ordered selected spent seq pk size
        same strict good parsed body rep w
    refine ⟨loaded, ptr, address, origin, target, u, method, t, d, ret, y, k, z, final,
      reached, last, done, ?_, result, result.result.site.1, result.result.site.2, ?_,
      publicRet, answer⟩
    · rw [ParserHistory, ite_eq_right bad]
      exact ⟨parsed, ls, rs, padL, padR, fields, trace⟩
    have test : returnedTest y = Script.scriptCheck .none coins i tx :=
      Core.Legacy.Readback.resultTest_eq ordered selected spent seq pk size same good
        done.returned.decision.entry.reached.last done.returned.keyBytes done.returned.shorter
        done.returned.digest
    rw [result.result.result, test]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
