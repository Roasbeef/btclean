import BtcLean.Impl.ISA.X86.Chain.RootRoom

/-!
  # The state of btcd's merkle root between two calls on x86-64

  * `root_open` names the facts about the state.
  * `root_state` proves that the state is still the same behind a stretch of code
    that writes to the locals only.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now Boxes)
open BtcLean.Impl.ISA.RV64.Chain (StoreAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- This pays for all moves of the array of the roots to new places. It has at most 64
roots. -/
def moveRoom (G : Program) (cap : Nat) : Nat := (64 - cap) * (G.fee + 8192)

/-- This pays for one id. -/
def idCost (G : Program) (tx : Tx) : Nat := 4 * G.fee + 2 * tx.strippedSize

/-- The ranges that the method uses. -/
abbrev rootRanges (a s d : Word) (cap : Nat) : List (Word × Nat) :=
  [(a + 18446744073709551520#64, 96), (s, 32), (d, 32 * cap), (a + 8#64, 72)]

/-- The state of the method calcMerkleRoot with `count` leaves and these roots in the
store. The array of the roots is at `d`. The method has created the cached values
`more`. The part `e` of the cost pays for more than the roots and their moves. -/
structure RootState (G : Program) (S : Given) (c : RootCall) (d : Word) (cap count : Nat)
    (roots : List Hash256) (more : List (Word × Nat)) (e : Nat) (m : Memory) : Prop where
  /-- The functions are loaded. -/
  code : Linked G.p BtcdMerkleAMD64.image m
  /-- The functions for sizes are loaded. -/
  sizes : Linked G.p BtcdSizesAMD64.image m
  /-- The storage of the method. -/
  now : Now G.base S c.A (c.u 4 + 18446744073709551520#64) (G.deep + 264)
    (rootRanges (c.u 4) c.s d cap) ((c.u 4, 8) :: rootRanges (c.u 4) c.s d cap) []
    (2 * G.fee * roots.length + moveRoom G cap + e) m
  /-- The caches of the transactions. -/
  boxes : Boxes G.base S c.A (c.u 4 + 18446744073709551520#64) (rootRanges (c.u 4) c.s d cap)
    c.bs c.txs c.hs more m
  /-- The array of the roots. -/
  array : Owned (reads G.p) (writes G.p) 8 (d, 32 * cap)
  /-- It meets no other range. -/
  away : Away (d, 32 * cap) [(c.u 4 + 18446744073709551520#64, 96), (c.s, 32),
    (c.u 4 + 8#64, 72), (c.u 4, 8)]
  /-- It is small. -/
  small : cap ≤ 1000
  /-- The store. -/
  at_ : StoreAt m c.s d cap count roots
  /-- It has room for the roots. -/
  fit : roots.length ≤ cap
  /-- The first argument. -/
  self : readLE m (c.u 4 + 40#64) 8 = c.s
  /-- The array of the transactions. -/
  list : readLE m (c.u 4 + 48#64) 8 = c.a
  /-- The number of transactions. -/
  len : readLE m (c.u 4 + 56#64) 8 = BitVec.ofNat 64 c.txs.length
  /-- The flag. -/
  flag : readLE m (c.u 4 + 72#64) 1 = if c.witness then 1#64 else 0#64

variable {G : Program} {S : Given} {c : RootCall} {d : Word} {cap count e e' : Nat}
  {roots : List Hash256} {more : List (Word × Nat)} {m heap : Memory}

/-- A move to a new array is paid. -/
theorem moveRoom_pays {len cap' : Nat} (few : len ≤ 64) (one : cap < len) (two : len ≤ cap') :
    moveRoom G cap' + moveCost G cap len ≤ moveRoom G cap := by
  obtain ⟨k, eq⟩ : ∃ k, 64 - cap = 64 - cap' + 1 + k := ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
  rw [moveRoom, moveRoom, moveCost, ite_eq_left one, eq, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

/-- Less of the cost is left. -/
theorem RootState.cheaper (h : RootState G S c d cap count roots more e m) (le : e' ≤ e) :
    RootState G S c d cap count roots more e' m :=
  have refl {rs : List (Word × Nat)} : Covered rs rs := fun s mem => ⟨s, mem, .refl⟩
  { h with now := h.now.less refl refl refl le_rfl (by omega) }

/-- Name the facts about the inputs and the state of the method. -/
macro (name := rootOpenTactic) "root_open " fix:ident st:ident mid:ident : tactic => do
  let id := Lean.mkIdent
  `(tactic|
    (have $(id `frame) := ($fix).frame
     have $(id `below) := ($fix).below
     have $(id `top) := ($fix).top
     have $(id `thread) := ($fix).thread
     have $(id `store) := ($fix).store
     have $(id `args) := ($fix).args
     have $(id `fa) := ($fix).frame_away
     have $(id `sa) := ($fix).store_away
     have ⟨$(id `top_now), $(id `base_now), $(id `thread_now), $(id `low_now), $(id `high_now),
       $(id `forward_now), $(id `back), $(id `saved)⟩ := $mid
     obtain ⟨$(id `code), $(id `sizes), $(id `now), $(id `boxes), $(id `array), $(id `away),
       $(id `small), $(id `at_), $(id `fit), $(id `self), $(id `list), $(id `len),
       $(id `flag)⟩ := $st
     have $(id `still) := ($(id `now)).world.still
     have $(id `skirts) := ($(id `now)).skirts
     try simp only [subLiteral] at $(id `top_now):ident $(id `base_now):ident $(id `saved):ident))

/-- Writes to the locals of the method keep the state. -/
theorem RootState.locals (fix : RootRoom G S c)
    (st : RootState G S c d cap count roots more e m)
    (code : Linked G.p BtcdMerkleAMD64.image heap) (sizes : Linked G.p BtcdSizesAMD64.image heap)
    (changes : Changes [(c.u 4 + 18446744073709551520#64, 88)] m heap) :
    RootState G S c d cap count roots more e heap := by
  have fa := fix.frame_away
  have sa := fix.store_away
  obtain ⟨-, -, now, boxes, array, away, small, ⟨data, size, room, leaves, roots'⟩, fit, self',
    list, len, flag⟩ := st
  have changes' : Changes (rootRanges (c.u 4) c.s d cap) m heap := by region
  exact ⟨code, sizes, now.stores changes', boxes.stores now.able (by region) changes', array,
    away, small, ⟨by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact, roots'.same (n := 32 * cap)
    (by omega) (by omega) (by region)⟩, fit, by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact⟩

end BtcLean.Impl.ISA.X86.Chain
