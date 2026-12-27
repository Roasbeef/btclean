import BtcLean.Impl.ISA.RV64.Parse.RowsLoop

/-!
  # The registers of Core's witness loop on RV64

  Checked claims:
  * `ItemRegs.held`: all values but the one of register 26.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word put)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The registers that the loops over the items of one witness stack do not
change. The stack has its header at `h`, which is 80 bytes behind the start of
its input. -/
structure ItemRegs (r : Nat → Word) (h : Word) (u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 368#64
  /-- The argument. -/
  u22 : u 22 = r 10
  /-- The largest size of one read. -/
  u23 : u 23 = 5000000#64
  /-- The input. -/
  u24 : u 24 = h - 80#64
  /-- The largest size of one read. -/
  u25 : u 25 = 5000000#64
  /-- The largest size of one read. -/
  u26 : u 26 = 5000000#64
  /-- The registers for threads and global data. -/
  kept : Keeps [3, 4] u r

/-- The registers without register 26, which the code sets at the start of each
batch. -/
theorem ItemRegs.held {r u : Nat → Word} {h w : Word} (s : ItemRegs r h (put u 26 w)) :
    u 2 = r 2 - 368#64 ∧ u 22 = r 10 ∧ u 23 = 5000000#64 ∧ u 24 = h - 80#64 ∧
      u 25 = 5000000#64 ∧ Keeps [3, 4] u r := by
  have ⟨u2, u22, u23, u24, u25, _, kept⟩ := s
  exact ⟨u2, u22, u23, u24, u25,
    keeps_cons (kept 3 (by simp)) (keeps_cons (kept 4 (by simp)) keeps_nil)⟩

end BtcLean.Impl.ISA.RV64.Parse
