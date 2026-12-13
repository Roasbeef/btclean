import BtcLean.Impl.ISA.LiveOutcome
import BtcLean.Impl.ISA.CursorBounds

/-!
  # Initial and continuing scanner states with the barrier enabled

  Checked claims:
  * The first scanner frame preserves a disjoint processor cursor
    and establishes a live tokenizer at position zero.
  * Only a true return needs a proof of the next iteration invariant.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer

namespace Scan

variable {m heap : Memory} {sp tok data slot base hits flag : Word} {size cap : Nat}
  {bytes : List UInt8}

/-- The mapped script and initialized tables remain available at
the new tokenizer, with no error and a nonzero barrier flag. -/
theorem Fresh.enabled (fresh : Fresh heap tok data (word bytes.length) (word cap))
    (framed : Framed m heap sp size)
    (safe : OutsideTables sp size data bytes.length slot base hits)
    (off : DisjointRead sp size flag 4) (enabled : readLE m flag 4 ≠ 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (data + word i) = bytes[i].toBitVec)
    (live : LiveTables m slot base hits) :
    LiveCursor heap tok data slot base hits flag bytes 0 cap := by
  obtain ⟨ptr, len, capacity, cursor, _, clear, _⟩ := fresh
  exact ⟨⟨ptr, len, by rw [cursor]; rfl, fun i hi => (framed.byte safe.1 hi).trans (contents i hi)⟩,
    framed.tables safe live, capacity, clear, fun eq => enabled ((framed _ _ off).symm.trans eq)⟩

/-- Local writes outside the cursor preserve its bounds. -/
theorem Framed.cursor {p stop : Word}
    (frame : Framed m heap sp size) (apart : DisjointRead sp size (p + 0x2550) 8)
    (valid : Barrier.InRange m p stop) : Barrier.InRange heap p stop := by
  rw [Barrier.InRange, frame _ _ apart]
  exact valid

end Scan

namespace Tokenizer

variable {protect readable : Word → Prop} {m out : Memory}
  {tok data slot base hits flag tab value : Word} {bytes : List UInt8} {pos cap : Nat}

/-- The caller needs the next iteration invariant only after a
successful return. -/
theorem LiveOutcome.report_success {ready : List UInt8 → Memory → Prop}
    (ok : LiveOutcome protect readable m out tok data slot base hits flag tab bytes pos cap value)
    (again : value = 1 → ∀ next, next ≤ bytes.length →
      LiveCursor out tok data slot base hits flag bytes next cap → ready (bytes.drop next) out) :
    Scan.Report ready (bytes.drop pos) out (tok + 40) base (value.truncate 8) := by
  by_cases yes : value = 1
  · exact ok.report (again yes)
  have result := ok.result
  cases h : Scan.read (bytes.drop pos) with
  | none =>
    rw [h] at result
    rw [Scan.Report, h, result]
    rfl
  | some pair =>
    rw [h] at result
    exact (yes result).elim

end Tokenizer

end BtcLean.Impl.ISA
