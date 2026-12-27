import BtcLean.Impl.ISA.RV64.Chain.LockValues

/-!
  # The heights of the spent coins in memory

  Checked claims:
  * `HeightTable.keep`: changes elsewhere keep the vector of heights.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

variable {p : Permissions} {m heap : Memory} {a b : Word} {hs : List Nat}

/-- A vector of heights at `a` with its entries at `b`. The caller owns the
entries. -/
structure HeightTable (p : Permissions) (a b : Word) (hs : List Nat) (m : Memory) : Prop where
  /-- The header of the vector. -/
  header : Shown p.readable 8 (a, 16)
  /-- The start of the entries. -/
  first : readLE m a 8 = b
  /-- The end of the entries. -/
  last : readLE m (a + 8#64) 8 = b + BitVec.ofNat 64 (4 * hs.length)
  /-- The entries are in the lower half of the addresses. -/
  room : b.toNat + 4 * hs.length < 2 ^ 63
  /-- The entries can be written. -/
  own : Owned p.readable p.writable 4 (b, 4 * hs.length)
  /-- The header is elsewhere. -/
  apart : Apart (b, 4 * hs.length) (a, 16)
  /-- The heights. -/
  values : HeightsAt b hs 0 m

/-- Changes elsewhere keep the vector. -/
theorem HeightTable.keep {r : Word × Nat} (table : HeightTable p a b hs m)
    (changes : Changes [r] m heap) (one : Apart r (a, 16)) (two : Apart r (b, 4 * hs.length)) :
    HeightTable p a b hs heap := by
  have small : hs.length < 2 ^ 61 := by
    have := table.room
    omega
  have start : Part (a, 8) (a, 16) := part_at At.base At.base (by decide)
  have stop : Part (a + 8#64, 8) (a, 16) := part_at At.add At.base (by decide)
  exact { table with
    first := (read_changes changes (clear_cons (one.mono_right start) clear_nil)).trans table.first
    last := (read_changes changes (clear_cons (one.mono_right stop) clear_nil)).trans table.last
    values := table.values.keep small changes two }

end BtcLean.Impl.ISA.RV64.Chain
