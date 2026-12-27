import BtcLean.Block.BlockHeader
import BtcLean.Impl.ISA.RV64.Chain.Objects.Given
import BtcLean.Impl.ISA.RV64.Chain.Slices

/-!
  # The fields of a new index entry in Core on RV64

  The node of the header table is at `z` and the index entry at offset 40. The constructor
  copies the header and clears the other fields.

  Checked claims:
  * `EntryFields.copied`: the fields survive a step that keeps their bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The fields that do not depend on the previous block. -/
structure EntryFields (z : Word) (x : BlockHeader) (m : Memory) : Prop where
  /-- The number of transactions is not known. -/
  count : readLE m (z + 112#64) 4 = 0#64
  /-- Nor is that of the whole chain. -/
  total : readLE m (z + 120#64) 8 = 0#64
  /-- The version. -/
  version : readLE m (z + 132#64) 4 = x.version.toBitVec.setWidth 64
  /-- The merkle root. -/
  root : Spells (z + 136#64) x.merkleRoot.bytes m
  /-- The time. -/
  time : readLE m (z + 168#64) 4 = x.time.toBitVec.setWidth 64
  /-- The compact target. -/
  bits : readLE m (z + 172#64) 4 = x.bits.toBitVec.setWidth 64
  /-- The nonce. -/
  nonce : readLE m (z + 176#64) 4 = x.nonce.toBitVec.setWidth 64

variable {z : Word} {x : BlockHeader} {m heap : Memory}

/-- The fields survive a step that keeps their bytes. -/
theorem EntryFields.copied (h : EntryFields z x m) (one : Copy m heap (z + 112#64) (z + 112#64) 16)
    (two : Copy m heap (z + 132#64) (z + 132#64) 48) : EntryFields z x heap := by
  obtain ⟨count, total, version, root, time, bits, nonce⟩ := h
  refine ⟨by rv_fact, by rv_fact, by rv_fact, fun i lt => ?_, by rv_fact, by rv_fact, by rv_fact⟩
  have copy := copy_slice (o := 4) (k := 32) two (by decide)
  rw [BitVec.add_assoc, show 132#64 + BitVec.ofNat 64 4 = 136#64 from rfl] at copy
  exact (copy i (lt_of_lt_of_eq lt x.merkleRoot.length_val)).trans (root i lt)

end BtcLean.Impl.ISA.RV64.Chain
