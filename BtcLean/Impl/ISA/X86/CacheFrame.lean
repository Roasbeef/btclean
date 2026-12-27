import BtcLean.Impl.ISA.StackBlock

/-!
  # The fixed parts of a function of the signature cache on x86-64

  Behind its prologue a function keeps the caller's registers, the stack guard
  and the return link in fixed slots. The frame says where these slots are and
  which parts of the stack block the body writes.

  Checked claims:
  * The slots and the parts that the body writes lie in the stack block and
    have no common byte.
-/

namespace BtcLean.Impl.ISA.X86.CacheTables

open BtcLean.Impl.Btcd.RiscV (Word)
open StackBlock (Within)

/-- The stack block of a function that uses `depth` bytes below its frame of
`size` bytes. The return link is on top of the frame. -/
abbrev block (depth size : Nat) : Word × Nat := (-BitVec.ofNat 64 depth, depth + size + 8)

/-- The slots that keep their value. -/
abbrev slots (table : List (Word × Nat)) (own : Word) (size : Nat) : List (Word × Nat) :=
  (own, 8) :: (BitVec.ofNat 64 size, 8) :: table.map fun s => (s.1, 8)

/-- The fixed parts of a function: its code, the slots of the saved registers
and of the stack guard, the size of its stack block, and the parts of this
block that its body writes. -/
structure Frame where
  /-- The linked address. -/
  base : Word
  /-- The linked bytes. -/
  code : Array (BitVec 8)
  /-- The slot of each saved register. -/
  table : List (Word × Nat)
  /-- The slot of the stack guard. -/
  own : Word
  /-- The number of bytes that it uses below the frame. -/
  depth : Nat
  /-- The size of the frame without the return link. -/
  size : Nat
  /-- The parts that the body writes. -/
  free : List (Word × Nat)
  /-- They lie in the stack block. -/
  inside : Within (block depth size) free := by decide
  /-- The slots lie outside these parts. -/
  clear : ∀ q ∈ slots table own size, ∀ f ∈ free, ∀ i : Fin q.2,
    f.2 ≤ (q.1 + BitVec.ofNat 64 i.val - f.1).toNat := by decide
  /-- They lie in the stack block. -/
  held : ∀ q ∈ slots table own size,
    (q.1 - (block depth size).1).toNat + q.2 ≤ (block depth size).2 := by decide

/-- The stack block of the function. -/
abbrev Frame.zone (F : Frame) : Word × Nat := block F.depth F.size

/-- The slots with their values: the stack guard, the return link and the
registers of the caller. -/
def Frame.values (F : Frame) (r : Nat → Word) (guard back : Word) : List (Word × Word) :=
  (F.own, guard) :: (BitVec.ofNat 64 F.size, back) :: F.table.map fun s => (s.1, r s.2)

end BtcLean.Impl.ISA.X86.CacheTables
