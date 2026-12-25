import BtcLean.Impl.ISA.RV64.Tactic

/-!
  # The registers of DupN and OverN between two copies on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Method.Copy

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The registers at the test of the loop. The number `w` belongs to the index
of the item, and `k` copies are left. -/
structure Test (stk : Word) (w k : Nat) (r : Nat → Word) : Prop where
  /-- The stack object. -/
  stack : r 10 = stk
  /-- The number for the index. -/
  index : (r 5).truncate 32 = BitVec.ofNat 32 w
  /-- The number of copies that are left. -/
  left : (r 11).truncate 32 = BitVec.ofNat 32 k

end BtcLean.Impl.ISA.RV64.Method.Copy
