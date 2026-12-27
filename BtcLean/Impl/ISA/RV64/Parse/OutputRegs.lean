import BtcLean.Impl.ISA.RV64.Parse.RowsLoop

/-!
  # The registers of the output reader on RV64

  Checked claims:
  * `OutputRegs.held`: all values but the one of register 20.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word put)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The registers that the loop does not change. The vector has its header at
`h`, `n` outputs follow and the current batch ends with number `goal`. -/
structure OutputRegs (r : Nat → Word) (h : Word) (n goal : Nat) (u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 144#64
  /-- The argument. -/
  u8 : u 8 = r 10
  /-- The end of the batch. -/
  u9 : u 9 = BitVec.ofNat 64 goal
  /-- One fifth modulo 2^64. -/
  u18 : u 18 = 14757395258967641293#64
  /-- The amount of a new output. -/
  u19 : u 19 = 18446744073709551615#64
  /-- The largest position that allows eight more bytes. -/
  u20 : u 20 = 18446744073709551607#64
  /-- The number of outputs. -/
  u21 : u 21 = BitVec.ofNat 64 n
  /-- The largest number of outputs in a vector. -/
  u22 : u 22 = 230584300921369395#64
  /-- The header. -/
  u26 : u 26 = h
  /-- The registers for threads and global data. -/
  kept : Keeps [3, 4] u r

/-- The registers without register 20, which the code sets at the start of each
batch. -/
theorem OutputRegs.held {r u : Nat → Word} {h : Word} {n goal : Nat} {w : Word}
    (s : OutputRegs r h n goal (put u 20 w)) :
    u 2 = r 2 - 144#64 ∧ u 8 = r 10 ∧ u 9 = BitVec.ofNat 64 goal ∧
      u 18 = 14757395258967641293#64 ∧ u 19 = 18446744073709551615#64 ∧
      u 21 = BitVec.ofNat 64 n ∧ u 22 = 230584300921369395#64 ∧ u 26 = h ∧ Keeps [3, 4] u r := by
  have ⟨u2, u8, u9, u18, u19, _, u21, u22, u26, kept⟩ := s
  exact ⟨u2, u8, u9, u18, u19, u21, u22, u26,
    keeps_cons (kept 3 (by simp)) (keeps_cons (kept 4 (by simp)) keeps_nil)⟩

end BtcLean.Impl.ISA.RV64.Parse
