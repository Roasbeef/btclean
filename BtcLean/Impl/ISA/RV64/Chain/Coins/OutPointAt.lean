import BtcLean.Impl.ISA.RV64.Chain.Objects.InputAt

/-!
# An outpoint in memory

`COutPoint` has 36 bytes: the hash and the number of the output.

Checked claims:

* `InputAt.point`: an input record starts with its outpoint.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {a : Word} {m : Memory}

/-- The outpoint at `a`. -/
structure OutPointAt (p : Permissions) (a : Word) (o : OutPoint) (m : Memory) : Prop where
  /-- The bytes can be read. -/
  shown : Shown p.readable 4 (a, 36)
  /-- The hash of the transaction. -/
  txid : Spells a o.txid.bytes m
  /-- The number of the output. -/
  vout : readLE m (a + 32#64) 4 = o.vout.toBitVec.setWidth 64

/-- The outpoint of an input record. -/
theorem InputAt.point {x : TxIn} (h : InputAt p a x m) : OutPointAt p a x.prevout m := by
  have shown := h.record.shown
  exact ⟨by region, h.txid, h.vout⟩

/-- It survives a step that keeps its bytes. -/
theorem OutPointAt.copied (h : OutPointAt p a o m) (copy : Copy m heap a a 36) :
    OutPointAt p a o heap := by
  obtain ⟨shown, txid, vout⟩ := h
  refine ⟨shown, fun i lt => ?_, by rv_fact⟩
  rw [copy i (by rw [Hash256.bytes, Hash256.length_val] at lt; omega)]
  exact txid i lt

end BtcLean.Impl.ISA.RV64.Chain
