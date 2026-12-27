import BtcLean.Impl.ISA.RV64.Parse.RawAt

/-!
  # A transaction object before its hashes are known

  Checked claims:
  * `BodyAt.frozen`: the object survives changes of writable bytes.
  * `Tighter.body`: fewer writable bytes do no harm.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Chain Wide

/-- The first 57 bytes of a transaction object at `a`: the parts of the
transaction and the flag for witness data. -/
structure BodyAt (p : Permissions) (a : Word) (tx : Tx) (m : Memory) : Prop where
  /-- The bytes. -/
  object : Given p 8 (a, 57)
  /-- The parts. -/
  raw : RawAt p a tx m
  /-- The flag for witness data. -/
  segwit : readLE m (a + 56#64) 1 = if tx.isSegWit then 1#64 else 0#64

variable {p q : Permissions} {a : Word} {tx : Tx} {m heap : Memory}

/-- The object survives changes of writable bytes. -/
theorem BodyAt.frozen (h : BodyAt p a tx m) (keep : Frozen p m heap) : BodyAt p a tx heap := by
  have field (o k : Nat) (fit : o + k ≤ 57) := h.object.field keep o k fit
  obtain ⟨object, ⟨record, inputs, witness, outputs, version, lockTime⟩, segwit⟩ := h
  refine ⟨object, ⟨record, inputs.frozen keep, ?_, outputs.frozen keep,
    (field 48 4 (by decide)).trans version, (field 52 4 (by decide)).trans lockTime⟩,
    (field 56 1 (by decide)).trans segwit⟩
  rw [object.first keep 8 (by decide)]
  exact witness.frozen keep

/-- Fewer writable bytes do no harm. -/
theorem Tighter.body (t : Tighter p q) (h : BodyAt p a tx m) : BodyAt q a tx m :=
  ⟨t.given h.object, t.raw h.raw, h.segwit⟩

end BtcLean.Impl.ISA.RV64.Parse
