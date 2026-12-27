import BtcLean.Impl.ISA.RV64.Chain.Objects.TxAt

/-!
  # The transactions of a block in the memory of Core

  A block holds a vector of shared pointers.

  Checked claims:
  * `TxRefAt.frozen`: a pointer and its transaction survive changes of
    writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {m heap : Memory} {a : Word}

/-- A shared pointer to a transaction. -/
structure TxRefAt (p : Permissions) (a : Word) (tx : Tx) (m : Memory) : Prop where
  /-- The pointer and the address of its counter. -/
  record : Given p 8 (a, 16)
  /-- The transaction. -/
  target : ∃ b, readLE m a 8 = b ∧ TxAt p b tx m

/-- The pointer survives changes of writable bytes. -/
theorem TxRefAt.frozen {tx : Tx} (h : TxRefAt p a tx m) (keep : Frozen p m heap) :
    TxRefAt p a tx heap := by
  obtain ⟨b, ptr, tx⟩ := h.target
  exact ⟨h.record, b, (h.record.first keep 8 (by decide)).trans ptr, tx.frozen keep⟩

instance steadyTxRef : Fact (Steady p (TxRefAt p)) := ⟨TxRefAt.frozen⟩

/-- The transactions of a block. -/
abbrev TxsAt (p : Permissions) : Word → List Tx → Memory → Prop := VectorAt p (TxRefAt p) 16

end BtcLean.Impl.ISA.RV64.Chain
