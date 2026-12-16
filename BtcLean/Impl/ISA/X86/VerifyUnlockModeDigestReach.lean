import BtcLean.Impl.ISA.X86.VerifyUnlockModeDigestRun

/-!
  # The regular x86-64 signing return

  The public checker consumes the digest through the actual
  signature-hash call and original coin selection.

  Checked claims:
  * Every regular method returns the independent digest under all writer choices.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash hiding inputCount
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

variable {method : UInt8}

open BtcLean.Script.Sighash (anyoneCanPay isSingle isNone)
open Core.Legacy (inputCount inputSource selectedInput inputSource_selected inputSource_valid)
variable {work : Fin 5 → Memory} {x : TxIn}
variable {sig pub : Script.Token} {coins : List Coin} {b : BtcLean.Block}
open Core.Legacy (inputPrefix selectedInput_valid)

variable {choices : Nat → Fin 5 → Memory} {size : hash.length = 20} {finish : State}

variable {link : Word} {r fin done : State} {rows : Nat → Fin 4 → Memory}
  {one two lock tag : Memory} {replies : Fin 3 → Memory} {ready endRows message : State}

/-- Every permitted comparison and writer response on this regular
method leads to a checked return and an independently matched test. -/
theorem reachLegacyRegular_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some method)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    letI := Core.Legacy.caller tx i coin
    ComparedThrough input.scriptSig.code.val hash sig.data pub.data
      (fun array ptr address _ v u => ∃ t d ctor back call,
        LegacyDecision tx i coin hash sig.data pub.data ptr address array method v u t d ∧
        ModeVersion method d ctor back call ∧
        ∀ choices : LegacyScratch, (∃ s, writeReply choices.version call = some s) ∧
          ∀ s, writeReply choices.version call = some s → ∃ r y,
            LegacyRegularReturn tx i coin hash sig.data pub.data method size ptr address array
            choices
              v u t d ctor back call s r y ∧
            returnedTest y = Script.scriptCheck .none coins i tx) := by
  let _ := Core.Legacy.caller tx i coin
  have limits := Spend.TxLimits.of_weight weight member
  apply (reachLegacyDecision limits selected seq pk size same good).extend
  intro array ptr address fresh invoked result v run before u site released
  rintro ⟨got, t, d, route⟩
  have eq := Option.some.inj (route.entry.reached.last.symm.trans last)
  subst got
  have bound := (seq.bounds sig (by simp)).2
  obtain ⟨ctor, back, call, entered⟩ := route.callModeVersion regular size bound
  refine ⟨t, d, ctor, back, call, route, entered, ?_⟩
  intro choices
  obtain ⟨response, all⟩ := entered.written route limits selected size bound choices.version
  refine ⟨response, ?_⟩
  intro s reply
  obtain ⟨r, y, ret⟩ :=
    (all s reply).returnRegular (w := choices) limits selected size bound good regular
  exact ⟨r, y, ret, ret.resume.agrees ordered selected spent seq pk size same good⟩

/-- Selecting any scratch witnesses a complete linked signing return
with the caller fields, operands, digest and independent test. -/
theorem existsLegacyRegular_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some method)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (choices : LegacyScratch) :
    ∃ array ptr address v u t d ctor back call s r y,
      LegacyRegularReturn tx i coin hash sig.data pub.data method size ptr address array
            choices
        v u t d ctor back call s r y ∧
      t.pc = coreAMD64SignatureHashBase ∧ r.pc = coreAMD64SignatureHashBase + 1107 ∧
      Returns permissions r (· = y) ∧ y.pc = coreAMD64CheckECDSASignatureBase + 393 ∧
      ShaReply.argument y.mem (y.regs 0) 32 =
        (Script.Sighash.legacy (Spend.keyHashCode hash sig.data) tx i method.toUInt32).bytes ∧
      Core.CheckerFields y.mem checker transaction i coin.output.value.toBitVec ∧
      BodyAt y.mem tx.body ∧ returnedTest y = Script.scriptCheck .none coins i tx := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨array, ptr, address, _, v, u, t, d, ctor, back, call, route, _, submit⟩ :=
    (reachLegacyRegular_of_weight weight member ordered selected spent seq pk size same good
      last regular).witness
  obtain ⟨⟨s, reply⟩, all⟩ := submit choices
  obtain ⟨r, y, ret, check⟩ := all s reply
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, done⟩ := ret.path
  exact ⟨array, ptr, address, v, u, t, d, ctor, back, call, s, r, y, ret, route.entry.pc,
    done.pc, ret.resume.restored.path, ret.resume.checker.1, ret.resume.digest,
    ret.fields.1, ret.fields.2, check⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
