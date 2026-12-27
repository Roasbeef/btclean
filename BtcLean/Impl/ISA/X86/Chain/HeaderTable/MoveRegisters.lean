import BtcLean.Impl.ISA.X86.Wide.Tactic

/-!
  # The registers of the loop that moves the nodes of the header table on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open Wide

/-- The registers that the loop does not change. The object is at `h` and the new array
at `b` has `n` words. The function was entered with the registers `r`. -/
structure MoveRegisters (h b : Word) (n : Nat) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 56#64
  /-- The object. -/
  u5 : u 5 = h
  /-- The number of buckets. -/
  u3 : u 3 = BitVec.ofNat 64 n
  /-- The array. -/
  u12 : u 12 = b
  /-- The word that leads to the first node. -/
  u9 : u 9 = h + 16#64
  /-- The word of the object for a single bucket. -/
  u10 : u 10 = h + 48#64
  /-- The direction flag is clear. -/
  forward : Forward u
  /-- The registers that the function does not use. -/
  kept : Keeps [14, 15] u r

end BtcLean.Impl.ISA.X86.Chain
