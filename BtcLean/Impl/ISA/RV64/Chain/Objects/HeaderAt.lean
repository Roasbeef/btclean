import BtcLean.Block.BlockHeader
import BtcLean.Impl.ISA.RV64.Chain.Objects.Given

/-!
  # A block header in the memory of Core

  Checked claims:
  * `HeaderAt.frozen`: the header survives changes of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {m heap : Memory} {a : Word}

/-- A header of 80 bytes. -/
structure HeaderAt (p : Permissions) (a : Word) (x : BlockHeader) (m : Memory) : Prop where
  /-- The object. -/
  object : Given p 4 (a, 80)
  /-- The version. -/
  version : readLE m a 4 = x.version.toBitVec.setWidth 64
  /-- The hash of the previous header. -/
  previous : Spells (a + 4#64) x.prevBlockHash.bytes m
  /-- The merkle root. -/
  root : Spells (a + 36#64) x.merkleRoot.bytes m
  /-- The time. -/
  time : readLE m (a + 68#64) 4 = x.time.toBitVec.setWidth 64
  /-- The compact target. -/
  bits : readLE m (a + 72#64) 4 = x.bits.toBitVec.setWidth 64
  /-- The nonce. -/
  nonce : readLE m (a + 76#64) 4 = x.nonce.toBitVec.setWidth 64

/-- A header survives changes of writable bytes. -/
theorem HeaderAt.frozen {x : BlockHeader} (h : HeaderAt p a x m) (keep : Frozen p m heap) :
    HeaderAt p a x heap := by
  have field (o k : Nat) (fit : o + k ≤ 80) := h.object.field keep o k fit
  refine ⟨h.object, (h.object.first keep 4 (by decide)).trans h.version, ?_, ?_,
    (field 68 4 (by decide)).trans h.time, (field 72 4 (by decide)).trans h.bits,
    (field 76 4 (by decide)).trans h.nonce⟩
  · exact h.object.spells keep 4 (by rw [Hash256.bytes, Hash256.length_val]; decide)
      h.previous
  · exact h.object.spells keep 36 (by rw [Hash256.bytes, Hash256.length_val]; decide) h.root

end BtcLean.Impl.ISA.RV64.Chain
