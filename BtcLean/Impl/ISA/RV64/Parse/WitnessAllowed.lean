import BtcLean.Impl.ISA.RV64.Parse.PairAt

/-!
  # The parameter that allows witness data on RV64

  A node reads blocks and transactions with the constant `TX_WITH_WITNESS`. The
  first part of the reader's argument points to it.

  Checked claims:
  * `WitnessAllowed.frozen`: the constant survives changes of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Chain Wide

/-- The first part of the pair at `q` points to the constant with the value 1. -/
structure WitnessAllowed (p : Permissions) (q : Word) (m : Memory) : Prop where
  /-- The address of the constant and its value. -/
  flag : ∃ f, readLE m q 8 = f ∧ Given p 1 (f, 1) ∧ readLE m f 1 = 1#64

variable {p : Permissions} {q : Word} {m heap : Memory}

/-- The constant survives changes of writable bytes. -/
theorem WitnessAllowed.frozen (h : WitnessAllowed p q m) (keep : Frozen p m heap)
    (same : readLE heap q 8 = readLE m q 8) : WitnessAllowed p q heap := by
  obtain ⟨f, ptr, given, one⟩ := h.flag
  exact ⟨f, same.trans ptr, given, (given.first keep 1 (by decide)).trans one⟩

end BtcLean.Impl.ISA.RV64.Parse
