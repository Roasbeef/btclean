import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FetchCoin
import BtcLean.Impl.ISA.RV64.Chain.Coins.TempCoin

/-!
# A call of `SpendCoin` of a coin cache

The caller asks for a coin that the cache or the view below has. The function moves the coin to
the caller's object. The frame has 64 bytes, and `FetchCoin` gets the stack under it.

Checked claims: none, this module has the description only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- A call of `SpendCoin` for the cache at `v` and the outpoint `o`, which has the coin `c`. -/
structure TakeSite (p : Permissions) (lib : Library) (H : Heap (Data p)) (B : CoinBase p H)
    (v : Word) (coins : UtxoSet) (s : CacheShape) (w : Word) (under : UtxoSet)
    (G : List (Word × Nat)) (o : OutPoint) (c : Coin) (k : Nat) (cell : Word) (r : Nat → Word)
    (m : Memory) : Prop where
  /-- The code and the libraries. -/
  setting : CoinSetting p lib H cell m
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (stackBelow (r 2) (k + 160))
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - BitVec.ofNat 64 (k + 160)) (k + 160)
  /-- The functions of the table need this much. -/
  deep : 4352 ≤ k
  /-- The stack pointer stays aligned. -/
  round : k % 16 = 0
  /-- The cache. -/
  holds : CacheHolds p H coreRV64CacheSlots B v coins s w under G m
  /-- The cache and the view below are not on the stack. -/
  off : ∀ f ∈ s.ranges v ++ G, Apart f (stackBelow (r 2) (k + 160))
  /-- The address of the cache. -/
  view : r 10 = v
  /-- The outpoint. -/
  point : OutPointAt p (r 11) o m
  /-- The call does not change the outpoint. -/
  still : Fixed p.writable (r 11, 36) ∨ H.Owned m (r 11) 36 ∧
    ∀ q ∈ s.ranges v ++ G ++ [stackBelow (r 2) (k + 160)], Apart q (r 11, 36)
  /-- There is room for one coin. -/
  room : ∃ j, cacheRoom B v m (j + (B.cost + 7))
  /-- The coin. -/
  found : coins.lookup o = some c
  /-- The program may use the caller's object. -/
  object : Owned p.readable p.writable 8 (r 12, 48)
  /-- The object is in use. -/
  objectTaken : H.Owned m (r 12) 48
  /-- It is apart from the view and from the stack. -/
  apart : ∀ q ∈ s.ranges v ++ G ++ [stackBelow (r 2) (k + 160)], Apart q (r 12, 48)
  /-- Its script is empty. -/
  empty : readLE m (r 12 + 36#64) 4 = 0#64

/-- The cache at `v` had the shape `s`, and the view below had the ranges `G`. The call has used
the ranges `S`. The cache stands for `coins` now, and the object at `a` has the coin `c`. -/
def Taken (p : Permissions) (H : Heap (Data p)) (B : CoinBase p H) (v : Word) (coins : UtxoSet)
    (s : CacheShape) (w : Word) (under : UtxoSet) (G : List (Word × Nat)) (c : Coin) (a : Word)
    (S : List (Word × Nat)) (m : Memory) (heap : Memory) : Prop :=
  ∃ z G' d, CacheHolds p H coreRV64CacheSlots B v coins z w under G' heap ∧
    ViewStep p H (cacheRoom B v) (s.ranges v ++ G) S (B.cost + 7) m
      (z.ranges v ++ G' ++ coinBlock d c) heap ∧
    TempCoin p H a c d heap ∧ ∀ b ∈ coinBlock d c, ∀ f ∈ z.ranges v ++ G', Apart f b

/-- The state after the call. -/
abbrev TakeDone (p : Permissions) (H : Heap (Data p)) (B : CoinBase p H) (v : Word)
    (coins : UtxoSet) (s : CacheShape) (w : Word) (under : UtxoSet) (G : List (Word × Nat))
    (o : OutPoint) (c : Coin) (k : Nat) (r : Nat → Word) (m : Memory) : State → Prop :=
  Handed H ⟨coreRV64SpendCoinBase, r, m⟩
    (s.ranges v ++ G ++ [stackBelow (r 2) (k + 160), (r 12, 48)]) fun q out => q 10 = 1#64 ∧
      Taken p H B v (coins.erase o) s w under G c (r 12) [stackBelow (r 2) (k + 160), (r 12, 48)]
        m out

/-- The frame of `SpendCoin` has 64 bytes and six registers. -/
abbrev spendSaves : List (Nat × Nat) :=
  [(8, 1), (16, 8), (24, 9), (32, 18), (40, 19), (48, 20)]

/-- The registers that the function does not use. -/
abbrev spendSame : List Nat := [3, 4, 21, 22, 23, 24, 25, 26, 27]

end BtcLean.Impl.ISA.RV64.Chain
