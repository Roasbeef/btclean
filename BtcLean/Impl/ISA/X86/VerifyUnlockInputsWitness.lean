import BtcLean.Impl.ISA.X86.VerifyUnlockInputsReach

/-!
  # An actual input-loop exit for every scratch assignment

  The original matching caller and its expected result stay tied
  to the checked writer path through all input records.

  Checked claims:
  * The original caller, selection and complete signing prefix are
    realized together at the first output branch.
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
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

variable {sig pub : Script.Token} {coins : List Coin} {b : BtcLean.Block}

/-- The actual version and count responses lead to the complete input
path for each assignment of the scratch contents. -/
theorem InputsThrough.witness {size : hash.length = 20}
    {next : State → State → State → State → Prop}
    (h : InputsThrough tx i input coin hash sig pub size next)
    (scratch first second : Memory) (work : Nat → Fin 4 → Memory) (extra : Memory) :
    ∃ ptr address array v u t d ctor back call s start out y,
      VersionWritten tx i coin hash sig.data pub.data ptr address array v u t d ctor back call
        scratch s ∧ CountWritten tx i hash sig.data s start out first second ∧
      InputsWritten tx.body i coin input hash sig.data size out y work extra ∧ next d s out y := by
  obtain ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, prior,
      count, every⟩ := CountThrough.witness h scratch first second
  obtain ⟨y, rows, rest⟩ := every work extra
  exact ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, y,
    prior, count, rows, rest⟩

/-- The selected spend reaches the output branch with every input
serialized, R14 at the count and the exact preimage prefix buffered.
The original checker fields and disjoint caller bytes remain live. -/
theorem existsInputs_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some 1)
    (scratch first second : Memory) (work : Nat → Fin 4 → Memory) (extra : Memory) :
    ∃ ptr address array v u t d ctor back call s start out y,
      VersionWritten tx i coin hash sig.data pub.data ptr address array v u t d ctor back call
        scratch s ∧ CountWritten tx i hash sig.data s start out first second ∧
      InputsWritten tx.body i coin input hash sig.data size out y work extra ∧
      decisionTest d = Script.scriptCheck .none coins i tx ∧
      Scan.Framed out.mem y.mem (scratchAt compactLink) 4896 ∧
      y.pc = coreAMD64SignatureHashBase + 960 ∧ y.regs 14 = word tx.body.inputs.val.length ∧
      (readLE y.mem (hashSP + 24) 4).truncate 32 = (word i).truncate 32 ∧
      readLE y.mem (writerContext + 96) 8 = word (inputsLength tx.body hash sig.data) ∧
      Core.Sha.Buffered y.mem writerContext
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash sig.data) tx.body i 1).take
          (inputsLength tx.body hash sig.data)) ∧
      Core.CheckerFields y.mem checker transaction i coin.output.value.toBitVec ∧
      BodyAt y.mem tx.body := by
  obtain ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, y, prior,
      count, rows, test, frame, _⟩ :=
    (reachInputs_of_weight weight member ordered selected spent seq pk size same good last).witness
      scratch first second work extra
  exact ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, y,
    prior, count, rows, test, frame, rows.result⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
