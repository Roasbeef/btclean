import BtcLean.Impl.ISA.X86.VerifyUnlockModeCountOrigin

/-!
  # The selected input reaches the ordinary count return

  The first four-byte response is still universally quantified. Each
  of its continuations admits arbitrary and independent scratch contents
  for the subsequent CompactSize writes.

  Checked claims:
  * The selected input reaches the helper return with the same expected
    Script test and the exact independent signing prefix.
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

/-- The full two-push path through every version response and every
choice of scratch for the two possible CompactSize writes. -/
def ModeCountThrough (method : UInt8) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (sig pub : Script.Token) (next : State → State → State → Prop) : Prop :=
  ModeThrough method tx i input coin hash sig pub (fun _ _ _ _ _ _ d s =>
    ∀ first second, ∃ start out,
      ModeCountWritten method tx i hash sig.data s start out first second ∧
      next d s out)

/-- Any continuation established after the actual version and count
writes holds on the same regular P2PKH route. -/
theorem reachModeCount (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    {next : State → State → State → Prop}
    (after : ∀ {ptr address array v u t d ctor back call scratch s start out first second},
      ModeWritten method tx i coin hash sig.data pub.data ptr address array
        v u t d ctor back call scratch s →
      ModeCountWritten method tx i hash sig.data s start out first second → next d s out) :
    ModeCountThrough method tx i input coin hash sig pub next := by
  apply reachModeVersion limits selected seq pk size same good last regular
  intro ptr address array v u t d ctor back call scratch s version first second
  obtain ⟨start, out, count⟩ :=
    version.writeCount limits selected size (seq.bounds sig (by simp)).2 first second
  exact ⟨start, out, count, after version count⟩

/-- For the selected matching spend the reached receiver contains the
exact initial signing bytes through the full input count. The signature
test at the earlier decision still agrees with the independent rule. -/
theorem reachModeCount_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    ModeCountThrough method tx i input coin hash sig pub (fun d _ out =>
      decisionTest d = Script.scriptCheck .none coins i tx ∧
      out.pc = coreAMD64SignatureHashBase + Eval.LegacyHash.countResume method ∧
      InputSource tx.body i coin hash sig.data out.mem ∧
      Core.Sha.Buffered out.mem writerContext
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash sig.data) tx.body i
          method.toUInt32).take
          (Core.Legacy.inputPrefix tx.body method.toUInt32).length)) := by
  have limits := Spend.TxLimits.of_weight weight member
  apply reachModeCount limits selected seq pk size same good last regular
  intro ptr address array v u t d ctor back call scratch s start out first second version count
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  exact ⟨version.decision.agrees weight member ordered selected spent seq pk size same good,
    count.result.1, count.inputSource version limits selected size (seq.bounds sig (by simp)).2,
    (count.preimage valid).2⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
