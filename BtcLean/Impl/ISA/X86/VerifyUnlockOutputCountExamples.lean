import BtcLean.Impl.ISA.X86.VerifyUnlockOutputCountWitness
import BtcLean.Impl.ISA.X86.VerifyUnlockInputsExamples

/-!
  # Two concrete output-count returns

  The parsed signatures differ by one scalar unit. Their ordinary
  streams agree through all three inputs and the single output count.

  Checked claims:
  * Both examples reach +1929 with the same 154-byte SHA prefix and distinct Script tests.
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

open Spend.LegacyHashExample

/-- The complete three-input fixture returns from the output count with
the actual count, selected index and 154-byte signing prefix. -/
def OutputCountExample (f : Fixture) (ok : Bool) : Prop :=
  ∀ scratch first second work extra tag payload,
    ∃ ptr address array v u t d ctor back call s start out y z,
    VersionWritten f.tx 2 f.coin f.hash f.signature.data f.key.data ptr address array
      v u t d ctor back call scratch s ∧
    CountWritten f.tx 2 f.hash f.signature.data s start out first second ∧
    InputsWritten f.tx.body 2 f.coin f.input f.hash f.signature.data f.size out y work extra ∧
    OutputCount f.tx.body 2 f.coin f.hash f.signature.data f.size y z tag payload ∧
    decisionTest d = ok ∧ z.pc = coreAMD64SignatureHashBase + 1929 ∧ z.regs 12 = 1 ∧
    (readLE z.mem (hashSP + 24) 4).truncate 32 = 2 ∧
    readLE z.mem (writerContext + 96) 8 = 154 ∧
    Core.Sha.Buffered z.mem writerContext (allPreimage.take 154)

/-- Both transactions reach the same 154-byte writer prefix. Their
independent Script tests differ. -/
theorem outputCountExamples :
    OutputCountExample signedAll true ∧ OutputCountExample invalidAll false := by
  have reached (f : Fixture) (ok : Bool) (fields : AllFields f)
      (expected : Script.scriptCheck .none allCoins 2 f.tx = ok)
      (len : (Core.Legacy.inputPrefix f.tx.body 1).length = 5)
      (records : f.tx.body.inputs.val.length = 3) (bound : f.signature.data.length = 71)
      (outputs : f.tx.body.outputs.val.length = 1)
      (same : Script.Sighash.legacyPreimage (Script.payToPubKeyHashScript f.hash)
        f.tx.body 2 1 = allPreimage) : OutputCountExample f ok := by
    obtain ⟨⟨block, weight, member⟩, order, coin, _, _, _, last, _⟩ := fields
    intro scratch first second work extra tag payload
    obtain ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, y, z, prior,
        written, rows, step, bit, site, walk, chosen, count, live, _⟩ :=
      existsOutputCount_of_weight weight member order f.selected coin f.seq f.pk f.size f.same
        f.good last scratch first second work extra tag payload
    have ne : f.signature.data ≠ f.hash := fun h => by
      rw [h, f.size] at bound
      contradiction
    have total : outputPrefixLength f.tx.body f.hash f.signature.data = 154 := by
      rw [outputPrefixLength, inputsLength, len, records, outputs,
        Spend.keyHashCode_length f.size, ite_eq_right ne]
      rfl
    rw [outputs] at walk
    rw [total] at count live
    rw [Spend.keyHashCode, ite_eq_right ne, same] at live
    exact ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, y, z, prior,
      written, rows, step, bit.trans expected, site, walk, chosen, count, live⟩
  exact ⟨reached signedAll true signedAll_fields signedAll_accepts rfl rfl
      (by decide +kernel) rfl rfl,
    reached invalidAll false invalidAll_fields invalidAll_rejects rfl rfl
      (by decide +kernel) rfl all_preimages.1⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
