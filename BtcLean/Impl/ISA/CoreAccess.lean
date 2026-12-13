import BtcLean.Impl.ISA.CoreHeap

/-!
  # Transaction reads in the linked Core finality tests

  Both binaries advance by 104 bytes per input and read the four-byte
  sequence field 72 bytes into the current element. The entry predicate
  requires access only to the fields the helper can read.

  Checked claims:
  * The two stack frames leave the vector pointer intact, so the
    original permissions suffice for the scan after the prologue.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV

/-- The sequence field of every represented input is readable. -/
def Sequences (permit : Word → Nat → Prop) (cursor : Word) : List (BitVec 32) → Prop
  | [] => True
  | _ :: xs => permit (cursor + 72) 4 ∧ Sequences permit (cursor + 104) xs

/-- The vector endpoints and all of the represented sequence fields
are readable. -/
def VectorAccess (permit : Word → Nat → Prop) (m : Memory) (tx : Word)
    (xs : List (BitVec 32)) : Prop :=
  permit tx 8 ∧ permit (tx + 8) 8 ∧ Sequences permit (readLE m tx 8) xs

/-- The transaction lock time, vector endpoints and sequence fields
are readable before the helper starts. -/
def TransactionAccess (permit : Word → Nat → Prop) (m : Memory) (tx : Word)
    (xs : List (BitVec 32)) : Prop :=
  permit (tx + 52) 4 ∧ VectorAccess permit m tx xs

/-- Stores inside the frame leave the vector start pointer intact and
preserve permissions on the current sequence list. -/
theorem TransactionAccess.after {permit : Word → Nat → Prop} {m out : Memory}
    {tx frame : Word} {size : Nat} {lock : BitVec 32} {xs : List (BitVec 32)}
    (access : TransactionAccess permit m tx xs) (heap : Heap m frame size tx lock xs)
    (same : ∀ a n, DisjointRead frame size a n → readLE out a n = readLE m a n) :
    TransactionAccess permit out tx xs := by
  have safe : DisjointRead frame size tx 8 := fun i hi => heap.header i (by omega)
  unfold TransactionAccess VectorAccess
  rw [same _ _ safe]
  exact access

end BtcLean.Impl.ISA.Core
