import BtcLean.Impl.ISA.RV64.Parse.RowsLoop

/-!
  # The registers of the input reader on RV64

  Checked claims:
  * `InputRegs.held`: all values but the one of register 20.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word put)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The registers that the loop does not change. The vector has its header at
`h` and the current batch ends with the input `goal`. -/
structure InputRegs (r : Nat → Word) (h : Word) (goal : Nat) (u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 176#64
  /-- The header. -/
  u8 : u 8 = h
  /-- The argument. -/
  u9 : u 9 = r 10
  /-- The sequence number of a new input. -/
  u19 : u 19 = 18446744073709551615#64
  /-- The largest position that allows four more bytes. -/
  u20 : u 20 = 18446744073709551611#64
  /-- The end of the batch. -/
  u21 : u 21 = BitVec.ofNat 64 goal
  /-- One thirteenth modulo 2^64. -/
  u23 : u 23 = 5675921253449092805#64
  /-- The registers for threads and global data. -/
  kept : Keeps [3, 4] u r

/-- The registers without register 20, which the code sets at the start of each
batch. -/
theorem InputRegs.held {r u : Nat → Word} {h : Word} {goal : Nat} {w : Word}
    (s : InputRegs r h goal (put u 20 w)) :
    u 2 = r 2 - 176#64 ∧ u 8 = h ∧ u 9 = r 10 ∧ u 19 = 18446744073709551615#64 ∧
      u 21 = BitVec.ofNat 64 goal ∧ u 23 = 5675921253449092805#64 ∧ Keeps [3, 4] u r := by
  have ⟨u2, u8, u9, u19, _, u21, u23, kept⟩ := s
  exact ⟨u2, u8, u9, u19, u21, u23,
    keeps_cons (kept 3 (by simp)) (keeps_cons (kept 4 (by simp)) keeps_nil)⟩

end BtcLean.Impl.ISA.RV64.Parse
