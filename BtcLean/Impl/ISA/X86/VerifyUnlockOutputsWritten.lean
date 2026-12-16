import BtcLean.Impl.ISA.X86.VerifyUnlockOutputWalk
import BtcLean.Impl.ISA.X86.VerifyUnlockOutputCountWitness

/-!
  # The complete output section of the x86-64 signing preimage

    The linked execution starts at the original selected spend and ends
  at the lock-time block. The only bytes still missing from the SHA
  prefix are the four-byte lock time and the four-byte method.

  Checked claims:
  * The prefix through all original outputs has the independent preimage length minus eight.
  * Both the selected caller and its original body survive all output writes.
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

open Eval.RowWriter

open Core.Legacy (OutputAt)

variable {sig pub : Script.Token} {coins : List Coin} {b : BtcLean.Block}

/-- The checked count and row calls, including their common final state. -/
structure OutputsWritten (body : TxBody) (i : Nat) (coin : Coin)
    (hash signature : List UInt8) (size : hash.length = 20) (s out : State)
    (first second : Memory) (work : Nat → Fin 4 → Memory) : Prop where
  /-- The same output count return starts the complete row walk. -/
  path : ∃ counted y, OutputCount body i coin hash signature size s counted first second ∧
    CheckedTrace permissions counted y ∧
    Nonempty (OutputTrace body i hash signature size work y body.outputs.val.length out)
  /-- All row writes respect the combined local and receiver bounds. -/
  frame : OutputFrame s.mem out.mem
  /-- Execution stops at the lock time. -/
  pc : out.pc = coreAMD64SignatureHashBase + 981
  /-- The receiver retains all outputs and the caller remains live. -/
  live : OutputCursor body i coin hash signature size body.outputs.val.length out

/-- All but the last eight bytes of the original preimage have been
written, with the final receiver count and caller fields intact. -/
theorem OutputsWritten.result
    (h : OutputsWritten body i coin hash signature size s out first second work) :
    let pre := Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) body i 1
    out.pc = coreAMD64SignatureHashBase + 981 ∧ out.regs 12 = word body.outputs.val.length ∧
    (readLE out.mem (hashSP + 24) 4).truncate 32 = (word i).truncate 32 ∧
    readLE out.mem (writerContext + 96) 8 = word (pre.length - 8) ∧
    Core.Sha.Buffered out.mem writerContext (pre.take (pre.length - 8)) ∧
    Core.CheckerFields out.mem checker transaction i coin.output.value.toBitVec ∧
    BodyAt out.mem body := by
  intro pre
  have len : (outputBytes body i hash signature size body.outputs.val.length).length =
      pre.length - 8 := by
    have width (n : UInt32) : (Codec.encode n).length = 4 := encodeBitVecLE_length 4 n.toBitVec
    rw [outputBytes, show pre = _ from
      (Core.Legacy.outputs_complete (sig := signature) h.live.source.valid size).symm,
      List.length_append, List.length_append, width, width]
    omega
  obtain ⟨count, stream⟩ := h.live.prefix le_rfl
  rw [len] at count stream
  exact ⟨h.pc, h.live.regs.2.2.2.1, h.live.source.flags.1, count, stream, h.live.source.fields⟩

/-- A method-one spend in a bounded block reaches the lock-time block
with every output already written, for all declared scratch choices. -/
theorem existsOutputs_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some 1)
    (scratch first second : Memory) (work : Nat → Fin 4 → Memory) (extra : Memory)
    (tag payload : Memory) (rows : Nat → Fin 4 → Memory) :
    let pre := Script.Sighash.legacyPreimage (Spend.keyHashCode hash sig.data) tx.body i 1
    ∃ ptr address array v u t d ctor back call s start out y z,
      VersionWritten tx i coin hash sig.data pub.data ptr address array v u t d ctor back call
        scratch s ∧ CountWritten tx i hash sig.data s start out first second ∧
      InputsWritten tx.body i coin input hash sig.data size out y work extra ∧
      OutputsWritten tx.body i coin hash sig.data size y z tag payload rows ∧
      decisionTest d = Script.scriptCheck .none coins i tx ∧
      z.pc = coreAMD64SignatureHashBase + 981 ∧ z.regs 12 = word tx.body.outputs.val.length ∧
      (readLE z.mem (hashSP + 24) 4).truncate 32 = (word i).truncate 32 ∧
      readLE z.mem (writerContext + 96) 8 = word (pre.length - 8) ∧
      Core.Sha.Buffered z.mem writerContext (pre.take (pre.length - 8)) ∧
      Core.CheckerFields z.mem checker transaction i coin.output.value.toBitVec ∧
      BodyAt z.mem tx.body := by
  obtain ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, y, counted,
      prior, count, inputs, done, bit, _⟩ :=
    existsOutputCount_of_weight weight member ordered selected spent seq pk size same good last
      scratch first second work extra tag payload
  obtain ⟨mid, z, path, trace, frame, site, live⟩ := done.writeOutputs rows
  have written : OutputsWritten tx.body i coin hash sig.data size y z tag payload rows :=
    ⟨⟨counted, mid, done, path, trace⟩, done.frame.trans frame, site, live⟩
  exact ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, y, z,
    prior, count, inputs, written, bit, written.result⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
