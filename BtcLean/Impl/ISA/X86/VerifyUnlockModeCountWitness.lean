import BtcLean.Impl.ISA.X86.VerifyUnlockModeCountReach

/-!
  # The reached version and input count

  The ordinary writer is a nonempty path. A concrete sequence of
  scratch memories suffices to expose the selected caller and each
  reached state, including the returned helper.

  Checked claims:
  * The measured count and SHA byte counter match the independent
    version and count prefix at SignatureHash the selected link.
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

/-- A continuation on the version path has an instance for every
choice of scratch memory at the first ordinary Write. -/
theorem ModeThrough.witness
    {next : Word → Word → Word → State → State → State → State → State → Prop}
    (run : ModeThrough method tx i input coin hash sig pub next) (scratch : Memory) :
    ∃ ptr address array v u t d ctor back call out,
      ModeWritten method tx i coin hash sig.data pub.data ptr address array
        v u t d ctor back call scratch out ∧ next ptr address array v u t d out := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨array, ptr, address, _, v, u, t, d, ctor, back, call, _, _, all⟩ :=
    ComparedThrough.witness run
  obtain ⟨⟨out, accepted⟩, step⟩ := all scratch
  exact ⟨ptr, address, array, v, u, t, d, ctor, back, call, out, step out accepted⟩

/-- The same input and version write lead to an actual count return
for each choice of the three scratch memories. -/
theorem ModeCountThrough.witness {next : State → State → State → Prop}
    (run : ModeCountThrough method tx i input coin hash sig pub next)
    (scratch first second : Memory) :
    ∃ ptr address array v u t d ctor back call s start out,
      ModeWritten method tx i coin hash sig.data pub.data ptr address array
        v u t d ctor back call scratch s ∧
      ModeCountWritten method tx i hash sig.data s start out first second ∧ next d s out := by
  obtain ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, version, more⟩ :=
    ModeThrough.witness run scratch
  obtain ⟨start, out, count, result⟩ := more first second
  exact ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, version, count, result⟩

/-- For every choice of scratch contents, the selected regular input
reaches offset 283 or 2130 with the exact signing prefix and byte count. The
decision's expected verification bit is still the independent Script test. -/
theorem existsModeCount_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (scratch first second : Memory) :
    ∃ ptr address array v u t d ctor back call s start out,
      ModeWritten method tx i coin hash sig.data pub.data ptr address array
        v u t d ctor back call scratch s ∧
      ModeCountWritten method tx i hash sig.data s start out first second ∧
      decisionTest d = Script.scriptCheck .none coins i tx ∧
      out.pc = coreAMD64SignatureHashBase + Eval.LegacyHash.countResume method ∧
      out.regs 5 = Eval.LegacyHash.countBP method (Core.Legacy.inputCount tx.body method.toUInt32) ∧
      InputSource tx.body i coin hash sig.data out.mem ∧
      readLE out.mem (writerContext + 96) 8 =
        word (Core.Legacy.inputPrefix tx.body method.toUInt32).length ∧
      Core.Sha.Buffered out.mem writerContext
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash sig.data) tx.body i
          method.toUInt32).take
          (Core.Legacy.inputPrefix tx.body method.toUInt32).length) := by
  obtain ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, prior,
      count, verdict, pc, live, data⟩ :=
    (reachModeCount_of_weight weight member ordered selected spent seq pk size same good last
      regular).witness
      scratch first second
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  exact ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, prior,
    count, verdict, pc, count.result.2.2.1, live, (count.preimage valid).1, data⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
