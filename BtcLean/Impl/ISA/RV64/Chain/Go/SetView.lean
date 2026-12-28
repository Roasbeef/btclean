import BtcLean.Impl.ISA.RV64.Chain.Go.Returned
import Mathlib.Data.Finset.Basic

/-!
  # Sets in the memory of the Go runtime

  A Go map without values is a set of keys. Its header and its tables lie in
  several ranges, and an insertion can add tables. The proofs do not look
  inside. They only use a relation between the memory and the set.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- The bytes of a key at `a`. -/
def keyAt (m : Memory) (a : Word) (n : Nat) : List (BitVec 8) :=
  (List.range n).map fun i => m (a + BitVec.ofNat 64 i)

/-- The map types without values: the address of the type, the size of a key
and the size of a group of eight slots. The keys are wire.OutPoint and
chainhash.Hash. -/
def setTypes : List (Word × Nat × Nat) := [(0x4e91c0#64, 36, 328), (0x4ec8a0#64, 32, 272)]

/-- How the runtime stores sets. -/
structure SetView where
  /-- The map at the address `p` with the type `t` has these keys. It lies in
  the ranges `ms` and has taken `c` from the heap. -/
  holds : (t : Word) → (m : Memory) → (p : Word) → (ms : List (Word × Nat)) →
    (keys : Finset (List (BitVec 8))) → (c : Nat) → Prop
  /-- A map takes at most this much from the heap for `n` keys. -/
  total : Nat → Nat

end BtcLean.Impl.ISA.RV64.Go
