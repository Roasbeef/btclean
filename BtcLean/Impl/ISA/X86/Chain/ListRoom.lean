import BtcLean.Impl.ISA.BlockImages.BtcdMerkleAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdSizesAMD64
import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # The frame of btcd's Block.Transactions on x86-64

  The method has a frame of 88 bytes with the return address of the next callee. Its
  caller has a place for the argument above the return address of the method.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The storage of the method and the facts about its caller. The method was entered
with the registers `u` and the memory `start`. The block is at `a`. -/
structure ListRoom (G : Program) (u : Nat → Word) (start : Memory) (a : Word) : Prop where
  /-- The frame. -/
  frame : Owned (reads G.p) (writes G.p) 8 (u 4 + 18446744073709551528#64, 88)
  /-- It is on the stack. -/
  below : (u 4 + 18446744073709551528#64).toNat + 8 ≤ G.top
  /-- The place of the argument. -/
  spill : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 8)
  /-- The place of the slice and of the flag. -/
  cells : Owned (reads G.p) (writes G.p) 8 (a + 72#64, 32)
  /-- The return address. -/
  top : Shown (reads G.p) 8 (u 4, 8)
  /-- It is on the stack. -/
  high : (u 4).toNat ≤ G.top
  /-- It is canonical. -/
  link : Canonical (readLE start (u 4) 8)
  /-- The goroutine. -/
  thread : u 14 = G.thread
  /-- The zero register. -/
  zero : u 46 = 0#64 ∧ u 47 = 0#64
  /-- The frame meets no other range. -/
  frame_away : Away (u 4 + 18446744073709551528#64, 88)
    [(u 4 + 8#64, 8), (a + 72#64, 32), (u 4, 8)]
  /-- The return address does not. -/
  link_away : Away (u 4, 8) [(u 4 + 8#64, 8), (a + 72#64, 32)]
  /-- The place of the argument does not meet the block. -/
  spill_away : Apart (u 4 + 8#64, 8) (a + 72#64, 32)

/-- What the frame and the block hold in the loop. The array of the `n` new pointers is
at `d`. -/
structure ListSlots (u : Nat → Word) (a d : Word) (n : Nat) (heap : Memory) : Prop where
  /-- The argument. -/
  self : readLE heap (u 4 + 8#64) 8 = a
  /-- The number of transactions. -/
  num : readLE heap (u 4 + 18446744073709551576#64) 8 = BitVec.ofNat 64 n
  /-- The array. -/
  list : readLE heap (u 4 + 18446744073709551600#64) 8 = d
  /-- The pointer of the slice. -/
  ptr : readLE heap (a + 72#64) 8 = d
  /-- Its length. -/
  len : readLE heap (a + 80#64) 8 = BitVec.ofNat 64 n
  /-- Its capacity. -/
  cap : readLE heap (a + 88#64) 8 = BitVec.ofNat 64 n

/-- The registers at the head of the loop for the transaction with the index `i`. -/
structure ListRegisters (a d : Word) (n i : Nat) (q : Nat → Word) : Prop where
  /-- The block. -/
  self : q 0 = a
  /-- The index. -/
  index : q 1 = BitVec.ofNat 64 i
  /-- The number of transactions. -/
  num : q 6 = BitVec.ofNat 64 n
  /-- The array. -/
  list : q 7 = d

/-- The functions that the method runs. -/
structure ListCode (G : Program) (heap : Memory) : Prop where
  /-- The method. -/
  merkle : Linked G.p BlockImages.BtcdMerkleAMD64.image heap
  /-- The sizes. -/
  sizes : Linked G.p BlockImages.BtcdSizesAMD64.image heap

/-- The ranges that the loop may write. The rest of the array has `j` pointers and starts
at `e`. -/
abbrev listCells (u : Nat → Word) (a e : Word) (j : Nat) : List (Word × Nat) :=
  [(u 4 + 18446744073709551528#64, 88), (u 4 + 8#64, 8), (a + 72#64, 32), (e, 8 * j)]

/-- Name the facts about the storage of the method. -/
macro (name := listOpenTactic) "list_open " room:ident mid:ident slots:ident code:ident :
    tactic => do
  let id := Lean.mkIdent
  `(tactic|
    (have $(id `frame) := ($room).frame
     have $(id `below) := ($room).below
     have $(id `spill) := ($room).spill
     have $(id `cells) := ($room).cells
     have $(id `top) := ($room).top
     have $(id `link) := ($room).link
     have $(id `thread) := ($room).thread
     have ⟨$(id `low_zero), $(id `high_zero)⟩ := ($room).zero
     have $(id `fa) := ($room).frame_away
     have $(id `la) := ($room).link_away
     have $(id `sa) := ($room).spill_away
     obtain ⟨$(id `merkle), $(id `sizes)⟩ := $code
     obtain ⟨$(id `top_now), $(id `base_now), $(id `thread_now), $(id `low_now),
       $(id `high_now), $(id `forward_now), $(id `back), $(id `saved)⟩ := $mid
     obtain ⟨$(id `self), $(id `num), $(id `list), $(id `ptr), $(id `len), $(id `cap)⟩ := $slots
     have $(id `still) := ($(id `now)).world.still
     have $(id `skirts) := ($(id `now)).skirts
     try simp only [subLiteral] at $(id `top_now):ident $(id `base_now):ident $(id `saved):ident))

end BtcLean.Impl.ISA.X86.Chain
