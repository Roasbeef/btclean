import BtcLean.Impl.ISA.X86.VerifyUnlockModePoint
import BtcLean.Impl.ISA.X86.VerifyUnlockModeCountWitness

/-!
  # The first effective outpoint on the weighted x86-64 path

  Checked claims:
  * Each response to the selected version and CompactSize calls reaches
    the same original record as the independent effective vector.
  * Arbitrary separate scratch choices for the two outpoint fields retain
    the current effective index and original selected row.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Compact
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {n : Nat} {bytes data : List UInt8} {start s w next : State} {scratch : Memory}

variable {method : UInt8}
variable {sig pub : Script.Token} {coins : List Coin} {b : BtcLean.Block}

open Eval.LegacyHash (pointReturn)
open Core.Legacy (inputPrefix inputSource inputSource_valid inputCount selectedInput_valid)

/-- A matching two-push input reaches both measured writer calls. The
returned contexts contain the exact prefixes before and after the output number. -/
theorem reachModePoint_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    let valid := (List.getElem?_eq_some_iff.mp selected).choose
    let active := Nat.zero_lt_of_lt (selectedInput_valid valid method.toUInt32)
    let x := tx.body.inputs.val[inputSource i 0 method.toUInt32]'(inputSource_valid valid active)
    let bytes := inputPrefix tx.body method.toUInt32
    let pre := Script.Sighash.legacyPreimage (Spend.keyHashCode hash sig.data) tx.body i
      method.toUInt32
    ModeCountThrough method tx i input coin hash sig pub (fun d _ out =>
      decisionTest d = Script.scriptCheck .none coins i tx ∧
      ∃ y, CheckedTrace permissions out y ∧ y.pc = coreAMD64SignatureHashBase + 324 ∧
        readLE y.mem (hashSP + 72) 8 = word (104 * i) ∧
        ∀ a b, ∃ mid endState,
          ModePointWrites method i y mid endState 0 bytes x a b ∧
          endState.pc = coreAMD64SignatureHashBase + pointReturn method ∧
          endState.regs 14 = 0 ∧ PointOffset method i 0 endState ∧
          Core.Sha.Buffered mid.mem writerContext (pre.take (bytes.length + 32)) ∧
          Core.Sha.Buffered endState.mem writerContext (pre.take (bytes.length + 36))) := by
  intro valid active x bytes pre
  have limits := Spend.TxLimits.of_weight weight member
  apply reachModeCount limits selected seq pk size same good last regular
  intro ptr address array v u t d ctor back call scratch s start out first second version count
  obtain ⟨y, path, site, _, offset, ready⟩ :=
    count.beginInputs version limits selected size (seq.bounds sig (by simp)).2
  refine ⟨version.decision.agrees weight member ordered selected spent seq pk size same good,
    y, path, site, offset, ?_⟩
  intro a b
  obtain ⟨mid, endState, pair, live⟩ := ready.point size site (fun _ => offset) active a b
  have messages := pair.preimage valid size regular active
  have atZero : modeBytes method tx.body i hash sig.data size 0 = bytes :=
    (Core.Legacy.inputPrefix_eq valid _).symm
  refine ⟨mid, endState, ?_, pair.pc, live.regs.2.2.1, pair.2.2, ?_⟩
  · rwa [← atZero]
  rw [← atZero]
  exact messages

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
