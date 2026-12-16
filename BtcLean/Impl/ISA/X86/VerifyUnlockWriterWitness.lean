import BtcLean.Impl.ISA.X86.VerifyUnlockWriterReach

/-!
  # A nonempty x86-64 version response path

  The earlier comparison admits a concrete response. For its
  selected writer request every scratch image gives a matching
  first reply and the same selected input remains installed.

  Checked claims:
  * The first write has an actual linked caller and admitted response.
  * The caller retains the input and checker fields at SignatureHash +262.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}

variable {sig pub : Script.Token} {coins : List Coin} {b : BtcLean.Block}

/-- A continuation on the version path has an instance for every
choice of scratch memory at the first ordinary Write. -/
theorem VersionThrough.witness
    {next : Word → Word → Word → State → State → State → State → State → Prop}
    (run : VersionThrough tx i input coin hash sig pub next) (scratch : Memory) :
    ∃ ptr address array v u t d ctor back call out,
      VersionWritten tx i coin hash sig.data pub.data ptr address array v u t d ctor back call
        scratch out ∧ next ptr address array v u t d out := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨array, ptr, address, _, v, u, t, d, ctor, back, call, _, _, all⟩ :=
    ComparedThrough.witness run
  obtain ⟨⟨out, accepted⟩, step⟩ := all scratch
  exact ⟨ptr, address, array, v, u, t, d, ctor, back, call, out, step out accepted⟩

/-- The ordinary P2PKH version is actually buffered at the return
address. The expected Script test is a functional check at the earlier
decision, separate from the checked first hash write. -/
theorem existsVersion_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some 1)
    (scratch : Memory) :
    ∃ ptr address array v u t d ctor back call out,
      VersionWritten tx i coin hash sig.data pub.data ptr address array v u t d ctor back call
        scratch out ∧
      decisionTest d = Script.scriptCheck .none coins i tx ∧
      out.pc = coreAMD64SignatureHashBase + 262 ∧
      Core.Sha.Buffered out.mem writerContext
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash sig.data) tx.body i 1).take 4) ∧
      BodyAt out.mem tx.body ∧ WriterFrame d.mem out.mem ∧
      readLE out.mem (hashSP + 728) 8 = readLE out.mem (out.fsBase + 40) 8 ∧
      Core.ScriptRange out.mem scriptCode
        (scriptCode + word (Spend.keyHashCode hash sig.data).length)
        (Spend.keyHashCode hash sig.data) := by
  obtain ⟨ptr, address, array, v, u, t, d, ctor, back, call, out, written, test, pc, data,
    body⟩ :=
    (reachVersion_of_weight weight member ordered selected spent seq pk size same good last).witness
      scratch
  exact ⟨ptr, address, array, v, u, t, d, ctor, back, call, out, written, test, pc, data, body,
    written.frame, written.saved.1, (written.operands size (seq.bounds sig (by simp)).2).2.1⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
