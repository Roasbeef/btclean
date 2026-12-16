import BtcLean.Impl.ISA.X86.VerifyUnlockModePointReach
import BtcLean.Impl.ISA.Spend.LegacyHashAllFields

/-!
  # An isolated nonzero input reaches the x86-64 outpoint writer

  Checked claims:
  * Method 0x81 signs input two at effective cursor zero.
  * The reached contexts hold exactly 37 and 41 bytes after the two writes.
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

/-- Each of the five independent scratch choices reaches the two linked
writes for input two, with byte offset 208 still in R12 at the second RET. -/
theorem isolatedPoint (version count extra id index : Memory) :
    ∃ ptr address array v u t d ctor saved call s start counted y mid out,
      let pre := Script.Sighash.legacyPreimage (Spend.keyHashCode bulk.hash bulk.signature.data)
        bulk.tx.body 2 0x81
      ModeWritten 0x81 bulk.tx 2 bulk.coin bulk.hash bulk.signature.data bulk.key.data
        ptr address array v u t d ctor saved call version s ∧
      ModeCountWritten 0x81 bulk.tx 2 bulk.hash bulk.signature.data s start counted count extra ∧
      CheckedTrace permissions counted y ∧ y.pc = coreAMD64SignatureHashBase + 324 ∧
      readLE y.mem (hashSP + 72) 8 = 208 ∧
      ModePointWrites 0x81 2 y mid out 0 (Core.Legacy.inputPrefix bulk.tx.body 0x81)
        bulk.input id index ∧
      mid.pc = coreAMD64SignatureHashBase + 364 ∧
      out.pc = coreAMD64SignatureHashBase + 392 ∧
      out.regs 14 = 0 ∧ out.regs 12 = 208 ∧
      Core.Sha.Buffered mid.mem writerContext (pre.take 37) ∧
      Core.Sha.Buffered out.mem writerContext (pre.take 41) := by
  have weight : (sampleAll bulk).WeightWithinLimit := by decide +kernel
  have member : bulk.tx ∈ (sampleAll bulk).txs.val := .head _
  let coins := [bulk.coin, bulk.coin, bulk.coin]
  have ordered : coins.length = bulk.tx.body.inputs.val.length := rfl
  have run := reachModePoint_of_weight weight member ordered bulk.selected (by rfl)
    bulk.seq bulk.pk bulk.size bulk.same bulk.good bulk_fields.2.1
    (fun h => bulk_fields.2.2.2.2 h.1)
  obtain ⟨ptr, address, array, v, u, t, d, ctor, saved, call, s, start, counted, prior,
    request, _, y, path, pc, offset, send⟩ :=
    run.witness version count extra
  obtain ⟨mid, out, pair, back, cursor, pos, fields⟩ := send id index
  refine ⟨ptr, address, array, v, u, t, d, ctor, saved, call, s, start, counted, y, mid, out,
    prior, request, path, pc, offset, ?_, ?_, back, cursor, pos, fields⟩
  · exact pair
  obtain ⟨⟨_, _, _, _, first⟩, _⟩ := pair
  exact first.pc

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
