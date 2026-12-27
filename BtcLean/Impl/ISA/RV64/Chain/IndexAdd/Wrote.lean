import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.Site

/-!
  # The memory that `AddToBlockIndex` changes on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The memory of the caller that the function may change: the stack, the pointer to the best
entry, the object, the array and the links of the header table, and the set of changed
entries. The index entries in the nodes `ks` do not belong to it. -/
def wroteParts (M b : Word) (n : Nat) (ks : List Word) (t : Shape) (r : Nat → Word) :
    List (Word × Nat) :=
  (r 2 - 5088#64, 5088) :: (r 12, 8) ::
    (linkParts (M + 480#64) b n ks ++ setParts (M + 128#64) t.list)

/-- What the function changes after the insertion of the node `z`: the stack below the saved
registers, the new entry, the pointer to the best entry and the set of changed entries. -/
def lateParts (M z : Word) (t : Shape) (r : Nat → Word) : List (Word × Nat) :=
  (r 2 - 5088#64, 4984) :: (z + 40#64, 152) :: (r 12, 8) :: setParts (M + 128#64) t.list

end BtcLean.Impl.ISA.RV64.Chain
