import BtcLean.Impl.ISA.RV64.Chain.Objects.Steady

/-!
  # A vector in the memory of Core

  A vector is a header with the start and the end of its records.

  Checked claims:
  * `VectorAt.frozen`: the vector survives changes of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {m heap : Memory} {a : Word} {step : Nat} {α : Type}
  {row : Word → α → Memory → Prop} {xs : List α}

/-- A vector: the header with its start and its end, and the records. They lie in
the lower half of the addresses, as everything in a user process does. -/
structure VectorAt (p : Permissions) (row : Word → α → Memory → Prop) (step : Nat) (a : Word)
    (xs : List α) (m : Memory) : Prop where
  /-- The header. -/
  header : Given p 8 (a, 24)
  /-- The records. -/
  rows : ∃ b, readLE m a 8 = b ∧ readLE m (a + 8#64) 8 = b + BitVec.ofNat 64 (step * xs.length) ∧
    b.toNat + step * xs.length < 2 ^ 63 ∧ Rows p row step b xs m

/-- A vector survives changes of writable bytes. -/
theorem VectorAt.frozen [Fact (Steady p row)] (h : VectorAt p row step a xs m)
    (keep : Frozen p m heap) : VectorAt p row step a xs heap := by
  obtain ⟨b, first, last, room, rows⟩ := h.rows
  exact ⟨h.header, b, (h.header.first keep 8 (by decide)).trans first,
    (h.header.field keep 8 8 (by decide)).trans last, room, rows.frozen keep⟩

end BtcLean.Impl.ISA.RV64.Chain
