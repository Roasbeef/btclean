import BtcLean.Impl.ISA.X86.VerifyUnlockInputsWitness
import BtcLean.Impl.ISA.Spend.LegacyHashAllVerdict

/-!
  # Both signing fixtures after all three input records

  Each run writes the same complete input prefix despite the
  changed signature in the unlocking script.

  Checked claims:
  * Both transactions reach the output stage with 153 buffered
    bytes and the original input selection still available.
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

open Spend.LegacyHashExample

/-- The complete three-input fixture reaches the output stage with
the actual count, selected index and 153-byte signing prefix. -/
def InputsExample (f : Fixture) (ok : Bool) : Prop :=
  ∀ scratch first second work extra, ∃ ptr address array v u t d ctor back call s start out y,
    VersionWritten f.tx 2 f.coin f.hash f.signature.data f.key.data ptr address array
      v u t d ctor back call scratch s ∧
    CountWritten f.tx 2 f.hash f.signature.data s start out first second ∧
    InputsWritten f.tx.body 2 f.coin f.input f.hash f.signature.data f.size out y work extra ∧
    decisionTest d = ok ∧ y.pc = coreAMD64SignatureHashBase + 960 ∧ y.regs 14 = 3 ∧
    (readLE y.mem (hashSP + 24) 4).truncate 32 = 2 ∧
    readLE y.mem (writerContext + 96) 8 = 153 ∧
    Core.Sha.Buffered y.mem writerContext (allPreimage.take 153)

/-- Both transactions reach the same 153-byte writer prefix. Their
independent Script tests differ. -/
theorem inputsExamples :
    InputsExample signedAll true ∧ InputsExample invalidAll false := by
  have reached (f : Fixture) (ok : Bool) (fields : AllFields f)
      (expected : Script.scriptCheck .none allCoins 2 f.tx = ok)
      (len : (Core.Legacy.inputPrefix f.tx.body 1).length = 5)
      (records : f.tx.body.inputs.val.length = 3) (bound : f.signature.data.length = 71)
      (same : Script.Sighash.legacyPreimage (Script.payToPubKeyHashScript f.hash)
        f.tx.body 2 1 = allPreimage) : InputsExample f ok := by
    obtain ⟨⟨block, weight, member⟩, order, coin, _, _, _, last, _⟩ := fields
    intro scratch first second work extra
    obtain ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, y, prior,
        written, point, bit, _, site, walk, chosen, count, live, _⟩ :=
      existsInputs_of_weight weight member order f.selected coin f.seq f.pk f.size f.same
        f.good last scratch first second work extra
    have ne : f.signature.data ≠ f.hash := fun h => by
      rw [h, f.size] at bound
      contradiction
    have total : inputsLength f.tx.body f.hash f.signature.data = 153 := by
      rw [inputsLength, len, records, Spend.keyHashCode_length f.size, ite_eq_right ne]
    rw [records] at walk
    rw [total] at count live
    rw [Spend.keyHashCode, ite_eq_right ne, same] at live
    exact ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, y, prior,
      written, point, bit.trans expected, site, walk, chosen, count, live⟩
  exact ⟨reached signedAll true signedAll_fields signedAll_accepts rfl rfl
      (by decide +kernel) rfl,
    reached invalidAll false invalidAll_fields invalidAll_rejects rfl rfl
      (by decide +kernel) all_preimages.1⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
