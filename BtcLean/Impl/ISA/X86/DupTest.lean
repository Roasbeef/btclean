import BtcLean.Impl.Btcd.RiscV.Machine

/-!
  # The registers at the loop test of DupN on x86-64

  This module contains no theorem.
-/

namespace BtcLean.Impl.ISA.X86.Dup

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The registers at the test of the loop. -/
structure Test (stk : Word) (n k : Nat) (r : Nat → Word) : Prop where
  /-- The stack object. -/
  stack : r 0 = stk
  /-- The number of copies. -/
  all : (r 1).truncate 32 = BitVec.ofNat 32 n
  /-- The number of copies that are left. -/
  left : (r 3).truncate 32 = BitVec.ofNat 32 k

end BtcLean.Impl.ISA.X86.Dup
