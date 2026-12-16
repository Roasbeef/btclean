import BtcLean.Impl.ISA.X86.VerifyUnlockOutputCount

/-!
  # The linked output count in the signing stream

  This boundary retains the incoming selection and actual helper
  return. The independent script test applies to the original spend
  and the proof ends before the first output.

  Checked claims:
  * All count responses extend the same input prefix with the original output count.
  * The selected invocation supplies the measured result and saved caller fields.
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

variable {body : TxBody} {mid : State} {work : Nat → Fin 4 → Memory} {extra : Memory}

variable {size : hash.length = 20}
variable {sig pub : Script.Token} {coins : List Coin} {b : BtcLean.Block}

/-- The bytes through the output count, before the first amount. -/
def outputPrefixLength (body : TxBody) (hash signature : List UInt8) : Nat :=
  inputsLength body hash signature +
    (CompactSize.encode (UInt64.ofNat body.outputs.val.length)).length

/-- The count return exposes the original checker and the corresponding
prefix of the independent signing preimage. -/
theorem OutputCount.result (h : OutputCount body i coin hash signature size s y first second) :
    y.pc = coreAMD64SignatureHashBase + 1929 ∧ y.regs 12 = word body.outputs.val.length ∧
    (readLE y.mem (hashSP + 24) 4).truncate 32 = (word i).truncate 32 ∧
    readLE y.mem (writerContext + 96) 8 = word (outputPrefixLength body hash signature) ∧
    Core.Sha.Buffered y.mem writerContext
      ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) body i 1).take
        (outputPrefixLength body hash signature)) ∧
    Core.CheckerFields y.mem checker transaction i coin.output.value.toBitVec ∧
    BodyAt y.mem body := by
  have valid := h.live.source.valid
  have len : (outputBytes body i hash signature size 0).length =
      outputPrefixLength body hash signature := by
    rw [outputBytes, Core.Legacy.outputs_start valid, List.length_append,
      Core.Legacy.records_length valid size le_rfl, ite_eq_left valid]
    rfl
  obtain ⟨count, stream⟩ := h.live.prefix (Nat.zero_le _)
  rw [len] at count stream
  exact ⟨h.pc, h.live.regs.2.2.2.1, h.live.source.flags.1, count, stream, h.live.source.fields⟩

/-- The selected method-one spend reaches the full output count at
+1929 for arbitrary scratch in the entire execution up to that return. -/
theorem existsOutputCount_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some 1)
    (scratch first second : Memory) (work : Nat → Fin 4 → Memory) (extra : Memory)
    (tag payload : Memory) :
    ∃ ptr address array v u t d ctor back call s start out y z,
      VersionWritten tx i coin hash sig.data pub.data ptr address array v u t d ctor back call
        scratch s ∧ CountWritten tx i hash sig.data s start out first second ∧
      InputsWritten tx.body i coin input hash sig.data size out y work extra ∧
      OutputCount tx.body i coin hash sig.data size y z tag payload ∧
      decisionTest d = Script.scriptCheck .none coins i tx ∧
      z.pc = coreAMD64SignatureHashBase + 1929 ∧ z.regs 12 = word tx.body.outputs.val.length ∧
      (readLE z.mem (hashSP + 24) 4).truncate 32 = (word i).truncate 32 ∧
      readLE z.mem (writerContext + 96) 8 = word (outputPrefixLength tx.body hash sig.data) ∧
      Core.Sha.Buffered z.mem writerContext
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash sig.data) tx.body i 1).take
          (outputPrefixLength tx.body hash sig.data)) ∧
      Core.CheckerFields z.mem checker transaction i coin.output.value.toBitVec ∧
      BodyAt z.mem tx.body := by
  obtain ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, y,
      prior, count, rows, bit, _⟩ :=
    existsInputs_of_weight weight member ordered selected spent seq pk size same good last
      scratch first second work extra
  have src := rows.outputSource prior count (seq.bounds sig (by simp)).2
  obtain ⟨z, done⟩ := rows.writeOutputCount src tag payload
  exact ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, y, z,
    prior, count, rows, done, bit, done.result⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
