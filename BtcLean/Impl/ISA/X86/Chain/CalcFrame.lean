import BtcLean.Impl.ISA.X86.Chain.BtcdRootStore

/-!
  # The frame of CalcMerkleRoot in btcd on x86-64

  The function CalcMerkleRoot has a frame of 160 bytes with the return address of the
  next callee. It keeps its arguments above its own return address. The proof of its
  parts follows these places.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now Boxes boxCells)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The ranges that the function uses. -/
abbrev calcRanges (a : Word) : List (Word × Nat) :=
  [(a + 18446744073709551456#64, 160), (a + 8#64, 64)]

/-- The state of the function CalcMerkleRoot between two calls. It was entered at
`start` with the registers `u`. -/
structure CalcFrame (G : Program) (S : Given) (u : Nat → Word) (start : Memory)
    (writes_ : List (Word × Nat)) (cost : Nat) (bs : List Word) (txs : List Tx)
    (hs more : List (Word × Nat)) (k : Nat) (r : Nat → Word) (m : Memory) : Prop where
  /-- The functions are loaded. -/
  code : Linked G.p BtcdMerkleAMD64.image m
  /-- The functions for sizes are loaded. -/
  sizes : Linked G.p BtcdSizesAMD64.image m
  /-- The storage of the function. -/
  now : Now G.base S ⟨u 4, writes_, cost, start⟩ (u 4 + 18446744073709551456#64) (G.deep + 360)
    (calcRanges (u 4)) ((u 4, 8) :: calcRanges (u 4)) [] k m
  /-- The caches of the transactions. -/
  boxes : Boxes G.base S ⟨u 4, writes_, cost, start⟩ (u 4 + 18446744073709551456#64)
    (calcRanges (u 4)) bs txs hs more m
  /-- The frame. -/
  frame : Owned (reads G.p) (writes G.p) 8 (u 4 + 18446744073709551456#64, 160)
  /-- The place of the result and of the arguments. -/
  args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 64)
  /-- The frame is on the stack. -/
  below : (u 4 + 18446744073709551456#64).toNat + 8 ≤ G.top
  /-- The return address. -/
  top : Shown (reads G.p) 8 (u 4, 8)
  /-- It is canonical. -/
  link : Canonical (readLE start (u 4) 8)
  /-- The goroutine. -/
  thread : u 14 = G.thread
  /-- The zero register. -/
  zero : u 46 = 0#64 ∧ u 47 = 0#64
  /-- The caches do not meet the return address. -/
  cells_away : Away (u 4, 8) (boxCells bs)
  /-- The registers and the saved words. -/
  mid : Midway G 152 u start r m

/-- Name the facts about the state of the function. -/
macro (name := calcOpenTactic) "calc_open " st:ident : tactic => do
  let id := Lean.mkIdent
  `(tactic|
    (obtain ⟨$(id `code), $(id `sizes), $(id `now), $(id `boxes), $(id `frame), $(id `args),
       $(id `below), $(id `top), $(id `link), $(id `thread), ⟨$(id `low_zero), $(id `high_zero)⟩,
       $(id `cells), ⟨$(id `top_now), $(id `base_now), $(id `thread_now), $(id `low_now),
       $(id `high_now), $(id `forward_now), $(id `back), $(id `saved)⟩⟩ := $st
     have $(id `still) := ($(id `now)).world.still
     have $(id `skirts) := ($(id `now)).skirts
     try simp only [subLiteral] at $(id `top_now):ident $(id `base_now):ident $(id `saved):ident))

end BtcLean.Impl.ISA.X86.Chain
