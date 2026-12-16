import BtcLean.Impl.ISA.X86.VerifyUnlockTinyStrict
import BtcLean.Impl.ISA.X86.VerifyUnlockAllWitness
import BtcLean.Impl.ISA.X86.VerifyUnlockPairWitness

/-!
  # Public witnesses for both short-form DER callers

  Each witness retains the public return and its restored registers.
  The method-one witnesses fix the significant fields before allowing
  any contents in the nested scratch regions.

  Checked claims:
  * Each short-form or strict signature has a joint reply witness
    with the status and Boolean of the independent Script rule.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open Core.SequencePool (payload)
open Eval.PubKey
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)

set_option maxRecDepth 65536

variable {hash left right : List UInt8} {i x z : Nat}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {tx : Tx} {coin : Coin} {input : TxIn} {method : UInt8} {block : BtcLean.Block}
  {sign pub : Script.Token} {coins : List Coin}

/-- The same public return after missing-output SINGLE restores
the original thread base and callee-saved registers. -/
theorem SinglePairResult.restored {out : State} {key signature : List UInt8} {ok : Bool}
    (h : SinglePairResult encode sig tx i coin hash signature key method left right ok out) :
    out.fsBase = 0x6000 ∧ GetOp.Restored registers out.regs := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, returned⟩ := h.path
  obtain ⟨_, _, _, _, _, _, _, _, decided⟩ := returned
  exact ⟨decided.2.1, decided.2.2.1⟩

/-- The selected short-form pair reaches the original public caller
with a restored return for each family of scratch memories. -/
theorem existsPublicShortAll_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some 1)
    (pair : ShortPair sign.data.dropLast left right x z)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    let verdict := Script.scriptCheck .none coins i tx
    ∀ choices : LegacyScratch, ∃ out,
      AllPairResult encode sig tx i input coin hash sign.data pub.data
        (compactField left) (compactField right) choices verdict out ∧
      out.pc = 0x5000 ∧ out.fsBase = 0x6000 ∧ GetOp.Restored registers out.regs ∧
      out.regs 0 = answer verdict ∧
      (readLE out.mem (registers 9) 4).truncate 32 = (if verdict then 0 else 2) := by
  have run := reachPublicShortAll_of_weight rep weight member
    ordered selected spent seq pk size same shape good last pair lo hi
  intro verdict choices
  obtain ⟨out, checked, pc, value, status⟩ := run.witness choices
  exact ⟨out, checked, pc, checked.restored.1, checked.restored.2, value, status⟩

/-- The selected short-form pair reaches the original public caller
with a restored return after the missing-output SINGLE path. -/
theorem existsPublicShortSingle_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32)
    (missing : tx.body.outputs.val.length ≤ i)
    (pair : ShortPair sign.data.dropLast left right x z)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    let verdict := Script.scriptCheck .none coins i tx
    ∃ out,
      SinglePairResult encode sig tx i coin hash sign.data pub.data method
        (compactField left) (compactField right) verdict out ∧
      out.pc = 0x5000 ∧ out.fsBase = 0x6000 ∧ GetOp.Restored registers out.regs ∧
      out.regs 0 = answer verdict ∧
      (readLE out.mem (registers 9) 4).truncate 32 = (if verdict then 0 else 2) := by
  have run := reachPublicShortSingle_of_weight rep weight member
    ordered selected spent seq pk size same shape good last single missing pair lo hi
  obtain ⟨out, checked, pc, value, status⟩ := run.witness
  exact ⟨out, checked, pc, checked.restored.1, checked.restored.2, value, status⟩

/-- The actual strict DER signature supplies one fixed pair of fields
with a restored return for each family of scratch memories. -/
theorem existsStrictAll_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some 1)
    (strict : Secp256k1.Der.isStrict sign.data.dropLast = true)
    (parsed : Spend.signatureParses sign.data.dropLast = true) :
    ∃ left right x z, ShortPair sign.data.dropLast left right x z ∧
      natOfBytes left < groupOrder ∧ natOfBytes right < groupOrder ∧
      let verdict := Script.scriptCheck .none coins i tx
      ∀ choices : LegacyScratch, ∃ out,
        AllPairResult encode sig tx i input coin hash sign.data pub.data
          (compactField left) (compactField right) choices verdict out ∧
        out.pc = 0x5000 ∧ out.fsBase = 0x6000 ∧ GetOp.Restored registers out.regs ∧
        out.regs 0 = answer verdict ∧
        (readLE out.mem (registers 9) 4).truncate 32 = (if verdict then 0 else 2) := by
  obtain ⟨a, b, x, z, pair, lo, hi, run⟩ :=
    reachStrictAll_of_weight rep weight member
      ordered selected spent seq pk size same shape good last strict parsed
  refine ⟨a, b, x, z, pair, lo, hi, ?_⟩
  intro verdict choices
  obtain ⟨out, checked, pc, value, status⟩ := run.witness choices
  exact ⟨out, checked, pc, checked.restored.1, checked.restored.2, value, status⟩

/-- The actual strict DER signature supplies one fixed pair of fields
with a restored return after the missing-output SINGLE path. -/
theorem existsStrictSingle_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32)
    (missing : tx.body.outputs.val.length ≤ i)
    (strict : Secp256k1.Der.isStrict sign.data.dropLast = true)
    (parsed : Spend.signatureParses sign.data.dropLast = true) :
    ∃ left right x z, ShortPair sign.data.dropLast left right x z ∧
      natOfBytes left < groupOrder ∧ natOfBytes right < groupOrder ∧
      let verdict := Script.scriptCheck .none coins i tx
      ∃ out,
        SinglePairResult encode sig tx i coin hash sign.data pub.data method
          (compactField left) (compactField right) verdict out ∧
        out.pc = 0x5000 ∧ out.fsBase = 0x6000 ∧ GetOp.Restored registers out.regs ∧
        out.regs 0 = answer verdict ∧
        (readLE out.mem (registers 9) 4).truncate 32 = (if verdict then 0 else 2) := by
  obtain ⟨a, b, x, z, pair, lo, hi, run⟩ :=
    reachStrictSingle_of_weight rep weight member
      ordered selected spent seq pk size same shape good last single missing strict parsed
  refine ⟨a, b, x, z, pair, lo, hi, ?_⟩
  obtain ⟨out, checked, pc, value, status⟩ := run.witness
  exact ⟨out, checked, pc, checked.restored.1, checked.restored.2, value, status⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
