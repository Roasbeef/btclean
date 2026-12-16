import BtcLean.Impl.ISA.X86.VerifyUnlockTrailerWitness
import BtcLean.Impl.ISA.X86.VerifyUnlockInputsExamples

/-!
  # Two complete preimages

  The parsed signatures differ by one scalar unit. Their ordinary
  streams agree through all three inputs and their single output,
  lock time and method.

  Checked claims:
  * Both examples reach +1045 with the same 172-byte preimage and distinct Script tests.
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

/-- The complete three-input fixture reaches the first Finalize setup with
the actual count, selected index and 172-byte preimage. -/
def TrailerExample (f : Fixture) (ok : Bool) : Prop :=
  ∀ scratch first second work extra tag payload choices lock method,
    ∃ ptr address array v u t d ctor back call s start out y z r,
    VersionWritten f.tx 2 f.coin f.hash f.signature.data f.key.data ptr address array
      v u t d ctor back call scratch s ∧
    CountWritten f.tx 2 f.hash f.signature.data s start out first second ∧
    InputsWritten f.tx.body 2 f.coin f.input f.hash f.signature.data f.size out y work extra ∧
    OutputsWritten f.tx.body 2 f.coin f.hash f.signature.data f.size y z tag payload choices ∧
    TrailerWritten f.tx.body 2 f.coin f.hash f.signature.data f.size z r lock method ∧
    decisionTest d = ok ∧ r.pc = coreAMD64SignatureHashBase + 1045 ∧ r.regs 12 = 1 ∧
    (readLE r.mem (hashSP + 24) 4).truncate 32 = 2 ∧
    readLE r.mem (writerContext + 96) 8 = 172 ∧
    Core.Sha.Buffered r.mem writerContext allPreimage

/-- Both transactions reach the same 172-byte preimage. Their
independent Script tests differ. -/
theorem trailerExamples :
    TrailerExample signedAll true ∧ TrailerExample invalidAll false := by
  have reached (f : Fixture) (ok : Bool) (fields : AllFields f)
      (expected : Script.scriptCheck .none allCoins 2 f.tx = ok)
      (bound : f.signature.data.length = 71)
      (outputs : f.tx.body.outputs.val.length = 1)
      (same : Script.Sighash.legacyPreimage (Script.payToPubKeyHashScript f.hash)
        f.tx.body 2 1 = allPreimage) : TrailerExample f ok := by
    obtain ⟨⟨block, weight, member⟩, order, coin, _, _, _, last, _⟩ := fields
    intro scratch first second work extra tag payload choices lock method
    obtain ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, y, z, r, prior,
        written, rows, step, complete, bit, site, walk, chosen, count, live, _⟩ :=
      existsTrailer_of_weight weight member order f.selected coin f.seq f.pk f.size f.same
        f.good last scratch first second work extra tag payload choices lock method
    have ne : f.signature.data ≠ f.hash := fun h => by
      rw [h, f.size] at bound
      contradiction
    rw [outputs] at walk
    rw [Spend.keyHashCode, ite_eq_right ne, same] at count live
    rw [all_preimages.2.2.2] at count
    exact ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, y, z, r, prior,
      written, rows, step, complete, bit.trans expected, site, walk, chosen, count, live⟩
  exact ⟨reached signedAll true signedAll_fields signedAll_accepts
      (by decide +kernel) rfl rfl,
    reached invalidAll false invalidAll_fields invalidAll_rejects
      (by decide +kernel) rfl all_preimages.1⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
