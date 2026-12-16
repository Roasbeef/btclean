import BtcLean.Impl.ISA.X86.VerifyUnlockModeIsolated
import BtcLean.Impl.ISA.Spend.LegacyHashAllFields

/-!
  # An isolated nonzero input reaches the output count test

  Checked claims:
  * Method 0x81 signs input two at effective cursor zero.
  * The reached receiver holds the exact 71-byte input prefix.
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

open Spend.LegacyHashExample
open private sampleAll from BtcLean.Impl.ISA.Spend.LegacyHashAllFields

/-- The 520-byte argument fixes the original source index at two.
The cursor reaches one and the stream reaches 71 bytes before outputs. -/
theorem isolatedRecord (version count extra : Memory) (work : Fin 5 → Memory) :
    ∃ ptr address array v u t d ctor saved call s start counted y out,
      let code := Spend.keyHashCode bulk.hash bulk.signature.data
      let pre := Script.Sighash.legacyPreimage code bulk.tx.body 2 0x81
      ModeWritten 0x81 bulk.tx 2 bulk.coin bulk.hash bulk.signature.data bulk.key.data
        ptr address array v u t d ctor saved call version s ∧
      ModeCountWritten 0x81 bulk.tx 2 bulk.hash bulk.signature.data s start counted count extra ∧
      CheckedTrace permissions counted y ∧ y.pc = coreAMD64SignatureHashBase + 324 ∧
      readLE y.mem (hashSP + 72) 8 = 208 ∧
      ModeChosen 0x81 bulk.tx.body 2 0 (Core.Legacy.inputPrefix bulk.tx.body 0x81)
        code bulk.input work y out ∧
      out.pc = coreAMD64SignatureHashBase + 960 ∧ out.regs 14 = 1 ∧
      readLE out.mem (writerContext + 96) 8 = 71 ∧
      Core.Sha.Buffered out.mem writerContext (pre.take 71) := by
  have weight : (sampleAll bulk).WeightWithinLimit := by decide +kernel
  have member : bulk.tx ∈ (sampleAll bulk).txs.val := .head _
  let coins := [bulk.coin, bulk.coin, bulk.coin]
  have ordered : coins.length = bulk.tx.body.inputs.val.length := rfl
  have run := reachModeIsolated_of_weight weight member ordered bulk.selected (by rfl)
    bulk.seq bulk.pk bulk.size bulk.same bulk.good bulk_fields.2.1
    (fun h => bulk_fields.2.2.2.2 h.1) (by decide)
  obtain ⟨ptr, address, array, v, u, t, d, ctor, saved, call, s, start, counted, prior,
    request, _, y, path, pc, offset, send⟩ :=
    run.witness version count extra
  obtain ⟨out, chosen, dst, idx, n, stream⟩ := send work
  have different : bulk.signature.data ≠ bulk.hash := fun eq => by
    have len := bulk_fields.1
    rw [eq, bulk.size] at len
    contradiction
  have size : (Spend.keyHashCode bulk.hash bulk.signature.data).length = 25 := by
    rw [Spend.keyHashCode_length bulk.size, ite_eq_right different]
  rw [size] at n stream
  exact ⟨ptr, address, array, v, u, t, d, ctor, saved, call, s, start, counted, y, out,
    prior, request, path, pc, offset, chosen, dst, idx, n, stream⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
