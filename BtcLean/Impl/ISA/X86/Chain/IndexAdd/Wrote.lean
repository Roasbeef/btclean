import BtcLean.Impl.ISA.X86.Chain.IndexAdd.Site

/-!
  # The memory that `AddToBlockIndex` changes on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Chain (Shape linkParts setParts)

/-- The memory of the caller that the insertion of a node into the table may change: the stack,
and the object, the array and the links of the table. The index entries in the nodes `ks` do
not belong to it. -/
def insertParts (M b : Word) (n : Nat) (ks : List Word) (r : Nat → Word) : List (Word × Nat) :=
  (r 4 - 4568#64, 4568) :: linkParts (M + 480#64) b n ks

/-- The memory of the caller that the function may change. This also has the pointer to the
best entry and the set of changed entries. -/
def wroteParts (M b : Word) (n : Nat) (ks : List Word) (t : Shape) (r : Nat → Word) :
    List (Word × Nat) :=
  (r 4 - 4568#64, 4568) :: (r 2, 8) ::
    (linkParts (M + 480#64) b n ks ++ setParts (M + 128#64) t.list)

/-- What the function changes while it fills the entry in the node `z`: the stack below the
saved registers, and the entry. -/
def entryParts (z : Word) (r : Nat → Word) : List (Word × Nat) :=
  [(r 4 - 4568#64, 4504), (z + 40#64, 152)]

/-- What the function changes after the insertion of the node `z`: the parts above, the pointer
to the best entry and the set of changed entries. -/
def lateParts (M z : Word) (t : Shape) (r : Nat → Word) : List (Word × Nat) :=
  (r 4 - 4568#64, 4504) :: (z + 40#64, 152) :: (r 2, 8) :: setParts (M + 128#64) t.list

end BtcLean.Impl.ISA.X86.Chain
