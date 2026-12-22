import BtcLean.Impl.ISA.RV64.VerifyBackupReturnedSigning

/-!
  # Both RV64 signing branches through the public return

  Checked claims:
  * The signature itself selects the legacy writer or the SINGLE shortcut.
  * Failed parses, either verification result and unexpected witnesses reach RET.
  * The restored registers and the status word agree with the selected Script input.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} {method : UInt8} {a b q first site : State}

open KeyHash (deleteFrame)
open Core.Legacy (image)
open BtcLean.Secp256k1

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {coins : List Coin}
  {block : BtcLean.Block}

open Core.SecpParse (Faithful LaxFields)
open KeyHash (AtEncoding CheckerRelease HelperReturned AtResult HashPost CheckerResumed)
open KeyHash.Lax
variable {x y p entry final : State} {ok empty : Bool} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {compact : Nat → Nat → Vector UInt8 64}
  {pad skip : Nat}

open Core.SequencePool (headers)
open BtcLean.Impl.ISA.SpendImages
variable {yes : Bool} {raw : State}

/-- Every measured transaction with a matching key hash, accepted
encoding and supported key shape reaches the original public return.
Its method byte, parse outcome and input witness determine the verdict. -/
theorem signedReturn_of_weight (flags : Flags)
    (valid : flags.witness = true → flags.p2sh = true)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (strict : flags.derSig = true → Der.isStrict signature.data.dropLast = true)
    (good : Spend.HasKeyShape key.data)
    (rep : Faithful encode compact) :
    ∃ result,
      ReturnedSigning encode compact flags tx i input coin hash signature key
        (Script.scriptCheck .none coins i tx) (Script.scriptCheck flags coins i tx) result ∧
      result.pc = 0x6200 ∧ GetOp.Restored (registers flags) result.regs ∧
      result.regs 10 = (if Script.scriptCheck flags coins i tx then 1 else 0) ∧
      (readLE result.mem 0x4000 4).truncate 32 =
        (pushStatus (Script.scriptCheck .none coins i tx)
          (Script.scriptCheck flags coins i tx)).truncate 32 := by
  let _caller : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  have pos := (seq.bounds signature (by simp)).1
  let method := signature.data[signature.data.length - 1]'(by omega)
  have last : signature.data.getLast? = some method := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  by_cases short : Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i
  · obtain ⟨loaded, ptr, address, array, fresh, s, t, h, path⟩ :=
      reachSingleResult_of_weight flags rep weight member ordered selected spent seq pk
        size same strict good last short.1 short.2
    obtain ⟨value, w, z, first, site, v, seen, q, x, request, via, post, resumed,
      replies, agrees⟩ := path.witness
    obtain ⟨y, final, result, checked, back, done⟩ :=
      replies.complete h seen seq size good valid agrees
    refine ⟨result, ⟨loaded, ptr, address, array, fresh, s, t, value, w, z, first, site, v,
      method, q, x, y, final, h, seen, request, ?_, resumed, checked, back, done⟩,
      done.observe⟩
    rw [SigningReturn, ite_eq_left short]
    exact ⟨via, post⟩
  obtain ⟨loaded, ptr, address, array, fresh, s, t, h, path⟩ :=
    reachRegularResult_of_weight flags rep weight member ordered selected spent seq pk
      size same strict good last short
  obtain ⟨value, w, z, first, site, v, seen, q, request, writer⟩ := path.witness
  obtain ⟨ret, x, trace, via, post, resumed, replies, agrees⟩ := writer.trace
  obtain ⟨y, final, result, checked, back, done⟩ :=
    replies.complete h seen seq size good valid agrees
  refine ⟨result, ⟨loaded, ptr, address, array, fresh, s, t, value, w, z, first, site, v,
    method, q, x, y, final, h, seen, request, ?_, resumed, checked, back, done⟩,
    done.observe⟩
  rw [SigningReturn, ite_eq_right short]
  exact ⟨ret, trace, via, post⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
