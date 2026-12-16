import BtcLean.Impl.ISA.X86.VerifyUnlockStrictRegular

/-!
  # Actual x86-64 returns for strict DER on regular methods

  A single choice of service replies connects the original caller,
  hash result, signature verifier and final checker cleanup. The
  resulting trace retains the actual compact branch and final status.

  Checked claims:
  * The measured return restores caller state and reports the
    Script verdict for every writer scratch family.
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

variable {hash signature key left right : List UInt8} {ptr address array : Word}
  {v u t d ctor back call s r y : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {size : hash.length = 20} {choices : LegacyScratch} {block : BtcLean.Block}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {sign pub : Script.Token} {coins : List Coin} {ok : Bool} {method : UInt8}

open Eval.LegacyHash

/-- One sequence through the ordinary digest, admitted service
replies and final return reports the given public status and Boolean. -/
structure RegularFieldsResult (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash signature key : List UInt8)
    (method : UInt8) (left right : List UInt8)
    (choices : LegacyScratch) (verdict : Bool) (out : State) : Prop where
  /-- The selected input belongs to the original transaction. -/
  selected : tx.body.inputs.val[i]? = some input
  /-- The signature and public key are shared by all three stages. -/
  path : letI := Core.Legacy.caller tx i coin
         ∃ size array ptr address v u t d ctor back call s r y k z,
           LegacyRegularReturn tx i coin hash signature key method size ptr address array choices
             v u t d ctor back call s r y ∧
           returnedTest y = verdict ∧
           StrictTrace encode sig signature key left right y k z verdict ∧
           PairReturn hash signature key ptr address array v u out
             (some (ResultCopy hash signature key ptr address array method v u t z)) verdict true
  /-- The exact verifier result and optional status are in the reached return state. -/
  result : out.pc = 0x5000 ∧ out.regs 0 = answer verdict ∧
    (readLE out.mem (registers 9) 4).truncate 32 = (if verdict then 0 else 2)

/-- The same actual public return restores the original thread
pointer and all caller registers covered by the calling convention. -/
theorem RegularFieldsResult.restored {out : State}
    (h : RegularFieldsResult encode sig tx i input coin hash signature key method left right
      choices ok out) :
    out.fsBase = 0x6000 ∧ GetOp.Restored registers out.regs := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, returned⟩ := h.path
  obtain ⟨_, _, _, _, _, _, _, _, decided⟩ := returned
  exact ⟨decided.2.1, decided.2.2.1⟩

/-- For any scratch family the admitted replies have a joint
witness ending at the original caller with the indicated result. -/
theorem PublicFieldsRegular.witness
    (h : PublicFieldsRegular encode sig tx i input coin hash sign pub method left right ok)
    (choices : LegacyScratch) :
    ∃ out, RegularFieldsResult encode sig tx i input coin hash sign.data pub.data method left right
      choices ok out ∧ out.pc = 0x5000 ∧ out.regs 0 = answer ok ∧
      (readLE out.mem (registers 9) 4).truncate 32 = (if ok then 0 else 2) := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨selected, size, reached⟩ := h
  obtain ⟨array, ptr, address, _, v, u, t, d, ctor, back, call, _, _, run⟩ :=
    ComparedThrough.witness reached
  obtain ⟨⟨s, reply⟩, all⟩ := run choices
  obtain ⟨r, y, k, route, agree, _, _, ⟨z, trace⟩, suffix⟩ := all s reply
  obtain ⟨out, done⟩ := suffix z trace.result
  exact ⟨out, ⟨selected, ⟨size, array, ptr, address, v, u, t, d, ctor, back, call, s, r, y, k, z,
    route, agree, trace, done⟩, done.result⟩, done.result⟩

/-- Every matching strictly encoded regular spend
with a parsed key has a checked return with the Script result
for each writer scratch family. -/
theorem existsEncodedRegular_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (strict : Secp256k1.Der.isStrict sign.data.dropLast = true) :
    ∃ left right x z, StrictFields sign.data.dropLast left right x z ∧
      let verdict := Script.scriptCheck .none coins i tx
      ∀ choices : LegacyScratch, ∃ out,
        RegularFieldsResult encode sig tx i input coin hash sign.data pub.data method
          left right choices verdict out ∧
        out.pc = 0x5000 ∧ out.fsBase = 0x6000 ∧ GetOp.Restored registers out.regs ∧
        out.regs 0 = answer verdict ∧
        (readLE out.mem (registers 9) 4).truncate 32 = (if verdict then 0 else 2) := by
  obtain ⟨a, b, x, z, pair, run⟩ :=
    reachEncodedRegular_of_weight rep weight member
      ordered selected spent seq pk size same shape good last regular strict
  refine ⟨a, b, x, z, pair, ?_⟩
  intro verdict choices
  obtain ⟨out, checked, pc, value, status⟩ := run.witness choices
  exact ⟨out, checked, pc, checked.restored.1, checked.restored.2, value, status⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
