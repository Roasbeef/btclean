import BtcLean.Impl.ISA.RV64.Chain.Connect.UndoRows

/-!
# The vector with the undo data of a block

Checked claims:

* `UndoVector.small`: the size of its block fits a word.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {c a : Word} {room : Nat}
  {rows : List (Word × List (Coin × Word))} {m : Memory}

/-- The vector object at `c` has the entries `rows` at `a`, and room for `room` entries. -/
structure UndoVector (p : Permissions) (H : Heap (Data p)) (c a : Word) (room : Nat)
    (rows : List (Word × List (Coin × Word))) (m : Memory) : Prop where
  /-- The program may read the object. -/
  object : Shown p.readable 8 (c, 24)
  /-- It is in use. -/
  mine : H.Owned m c 24
  /-- The start of the vector. -/
  first : readLE m c 8 = a
  /-- The end of its entries. -/
  last : readLE m (c + 8#64) 8 = a + BitVec.ofNat 64 (24 * rows.length)
  /-- The end of its block. -/
  edge : readLE m (c + 16#64) 8 = a + BitVec.ofNat 64 (24 * room)
  /-- The entries fit. -/
  fit : rows.length ≤ room
  /-- The program may use the block. -/
  own : Owned p.readable p.writable 8 (a, 24 * room)
  /-- There is a block, or the pointers are null. -/
  live : room = 0 ∧ a = 0#64 ∨ 0 < room ∧ a ≠ 0#64 ∧ H.block m a (24 * room)
  /-- The entries. -/
  entries : UndoRows p H a rows m
  /-- The blocks are apart from each other. -/
  gaps : ((a, 24 * room) :: undoOwn rows).Pairwise Apart
  /-- The object is not in them. -/
  outer : ∀ g ∈ (a, 24 * room) :: undoOwn rows, Apart g (c, 24)

/-- The size of the block fits a word. -/
theorem UndoVector.small (h : UndoVector p H c a room rows m) : 24 * room < 2 ^ 64 := by
  have fits := h.own.read.1
  rcases h.live with ⟨rfl, -⟩ | ⟨-, nonzero, -⟩
  · decide
  · have : a.toNat ≠ 0 := fun eq => nonzero (BitVec.eq_of_toNat_eq eq)
    dsimp only at fits
    omega

end BtcLean.Impl.ISA.RV64.Chain
