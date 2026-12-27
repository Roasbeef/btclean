import BtcLean.Impl.ISA.RV64.Chain.Go.Boxes
import BtcLean.Impl.ISA.RV64.Chain.RootRoom

/-!
  # The state of btcd's merkle root between two calls
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- This pays for all moves of the array of the roots to new places. It has at most 64
roots. -/
def moveRoom (G : Program) (cap : Nat) : Nat := (64 - cap) * (G.fee + 8192)

/-- This pays for one id. -/
def idCost (G : Program) (tx : Tx) : Nat := 4 * G.fee + 2 * tx.strippedSize

/-- The state of the method calcMerkleRoot with `count` leaves and these roots in the
store. The array of the roots is at `d`. The method has created the cached values
`more`. The part `e` of the cost pays for more than the roots and their moves. -/
structure RootState (G : Program) (S : Given) (c : RootCall) (d : Word) (cap count : Nat)
    (roots : List Hash256) (more : List (Word × Nat)) (e : Nat) (m : Memory) : Prop where
  /-- The jumps between distant functions are loaded. -/
  jumps : Linked G.p BtcdJumpsRV64.image m
  /-- The functions are loaded. -/
  code : Linked G.p BtcdMerkleRV64.image m
  /-- The functions for sizes are loaded. -/
  sizes : Linked G.p BtcdSizesRV64.image m
  /-- The storage of the method. -/
  now : Now G S c.A c.sp (G.deep + 264) [(c.sp, 88), (c.s, 32), (d, 32 * cap), (c.sp + 96#64, 72)]
    [(c.sp, 88), (c.s, 32), (d, 32 * cap), (c.sp + 96#64, 72)] []
    (2 * G.fee * roots.length + moveRoom G cap + e) m
  /-- The caches of the transactions. -/
  boxes : Boxes G S c.A c.sp [(c.sp, 88), (c.s, 32), (d, 32 * cap), (c.sp + 96#64, 72)]
    c.bs c.txs c.hs more m
  /-- The array of the roots. -/
  array : Owned G.p.readable G.p.writable 8 (d, 32 * cap)
  /-- It meets no other range. -/
  away : Away (d, 32 * cap) [(c.sp, 88), (c.s, 32), (c.sp + 96#64, 72)]
  /-- It is small. -/
  small : cap ≤ 1000
  /-- The store. -/
  at_ : StoreAt m c.s d cap count roots
  /-- It has room for the roots. -/
  fit : roots.length ≤ cap
  /-- The return address is in the frame. -/
  link : readLE m c.sp 8 = c.back
  /-- The first argument. -/
  self : readLE m (c.sp + 128#64) 8 = c.s
  /-- The array of the transactions. -/
  list : readLE m (c.sp + 136#64) 8 = c.a
  /-- The number of transactions. -/
  len : readLE m (c.sp + 144#64) 8 = BitVec.ofNat 64 c.txs.length
  /-- The flag. -/
  flag : readLE m (c.sp + 160#64) 1 = if c.witness then 1#64 else 0#64

variable {G : Program} {S : Given} {c : RootCall} {d : Word} {cap count e e' : Nat}
  {roots : List Hash256} {more : List (Word × Nat)} 

/-- A move to a new array is paid. -/
theorem moveRoom_pays {len cap' : Nat} (few : len ≤ 64) (one : cap < len) (two : len ≤ cap') :
    moveRoom G cap' + moveCost G cap len ≤ moveRoom G cap := by
  obtain ⟨k, eq⟩ : ∃ k, 64 - cap = 64 - cap' + 1 + k := ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
  rw [moveRoom, moveRoom, moveCost, ite_eq_left one, eq, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

/-- Less of the cost is left. -/
theorem RootState.cheaper {S : Given} {c : RootCall} {d : Word} {count e e' : Nat}
    {roots : List Hash256} {more : List (Word × Nat)} {m : Memory}
    (h : RootState G S c d cap count roots more e m) (le : e' ≤ e) :
    RootState G S c d cap count roots more e' m :=
  have refl {rs : List (Word × Nat)} : Covered rs rs := fun s mem => ⟨s, mem, .refl⟩
  { h with now := h.now.less refl refl refl le_rfl (by omega) }

end BtcLean.Impl.ISA.RV64.Chain
