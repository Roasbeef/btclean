import BtcLean.Impl.ISA.X86.VerifyUnlockCountReach

/-!
  # The reached version and input count

  The ordinary writer is a nonempty path. A concrete sequence of
  scratch memories suffices to expose the selected caller and each
  reached state, including the returned helper.

  Checked claims:
  * The measured count and SHA byte counter match the independent
    version and count prefix at SignatureHash offset 2130.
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

variable {sig pub : Script.Token} {coins : List Coin} {b : BtcLean.Block}

/-- The same input and version write lead to an actual count return
for each choice of the three scratch memories. -/
theorem CountThrough.witness {next : State → State → State → Prop}
    (run : CountThrough tx i input coin hash sig pub next) (scratch first second : Memory) :
    ∃ ptr address array v u t d ctor back call s start out,
      VersionWritten tx i coin hash sig.data pub.data ptr address array v u t d ctor back call
        scratch s ∧ CountWritten tx i hash sig.data s start out first second ∧ next d s out := by
  obtain ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, version, more⟩ :=
    VersionThrough.witness run scratch
  obtain ⟨start, out, count, result⟩ := more first second
  exact ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, version, count, result⟩

/-- For every choice of scratch contents, the selected method-one input
reaches offset 2130 with the exact signing prefix and byte count. The
decision's expected verification bit is still the independent Script test. -/
theorem existsCount_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some 1)
    (scratch first second : Memory) :
    ∃ ptr address array v u t d ctor back call s start out,
      VersionWritten tx i coin hash sig.data pub.data ptr address array v u t d ctor back call
        scratch s ∧ CountWritten tx i hash sig.data s start out first second ∧
      decisionTest d = Script.scriptCheck .none coins i tx ∧
      out.pc = coreAMD64SignatureHashBase + 2130 ∧ out.regs 5 = word tx.body.inputs.val.length ∧
      CountLive tx.body i coin (Spend.keyHashCode hash sig.data) out ∧
      readLE out.mem (writerContext + 96) 8 = word (Core.Legacy.inputPrefix tx.body 1).length ∧
      Core.Sha.Buffered out.mem writerContext
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash sig.data) tx.body i 1).take
          (Core.Legacy.inputPrefix tx.body 1).length) := by
  obtain ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, prior,
      count, verdict, live, data⟩ :=
    (reachCount_of_weight weight member ordered selected spent seq pk size same good last).witness
      scratch first second
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  exact ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, prior,
    count, verdict, live.pc, count.result.2.2.1, live, (count.preimage valid).1, data⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
