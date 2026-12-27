import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoin
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheHolds
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FrameHeld

/-!
# A call of `AddCoin` for a coin cache

The caller has an object with a coin. The function moves the coin into the entry of the outpoint.

Checked claims: none, this module has the description only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- A call of `AddCoin` for the cache at `v`, the outpoint `o` and the coin `c`, whose script is
at `d`. -/
structure StoreSite (p : Permissions) (lib : Library) (H : Heap (Data p)) (B : CoinBase p H)
    (v : Word) (coins : UtxoSet) (s : CacheShape) (w : Word) (under : UtxoSet)
    (G : List (Word × Nat)) (o : OutPoint) (c : Coin) (d : Word) (cell : Word) (r : Nat → Word)
    (m : Memory) : Prop where
  /-- The code and the libraries. -/
  setting : CoinSetting p lib H cell m
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4480#64, 4480)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4480#64) 4480
  /-- The cache. -/
  holds : CacheHolds p H coreRV64CacheSlots B v coins s w under G m
  /-- The cache and the view below are not on the stack. -/
  off : ∀ f ∈ s.ranges v ++ G, Apart (r 2 - 4480#64, 4480) f
  /-- The address of the cache. -/
  view : r 10 = v
  /-- The outpoint. -/
  point : OutPointAt p (r 11) o m
  /-- The call does not change the outpoint. -/
  still : Fixed p.writable (r 11, 36) ∨ H.Owned m (r 11) 36 ∧
    ∀ q ∈ s.ranges v ++ G ++ [(r 2 - 4480#64, 4480)], Apart q (r 11, 36)
  /-- There is room for one entry. -/
  room : ∃ j, cacheRoom B v m (j + 7)
  /-- The coin object of the caller. -/
  object : TempCoin p H (r 12) c d m
  /-- The object is apart from the view and from the stack. -/
  apart : ∀ q ∈ s.ranges v ++ G ++ [(r 2 - 4480#64, 4480)], Apart q (r 12, 48)
  /-- So is the block of the script, which is also apart from the object. -/
  block : ∀ b ∈ coinBlock d c, ∀ q ∈ s.ranges v ++ G ++ [(r 2 - 4480#64, 4480), (r 12, 48)],
    Apart q b
  /-- The size of the script fits a signed number of 32 bits. -/
  small : c.output.scriptPubKey.code.val.length + 29 < 2 ^ 31
  /-- The caller allows that a coin is replaced, or there is no coin. -/
  fresh : c.isSpendable = true → r 13 ≠ 0#64 ∨ coins.lookup o = none

/-- What the caller has after the call. The cache stands for `coins` now. -/
def StoreBack (p : Permissions) (H : Heap (Data p)) (slots : Word × Word) (B : CoinBase p H)
    (v : Word) (coins : UtxoSet) (s : CacheShape) (w : Word) (under : UtxoSet)
    (G : List (Word × Nat))
    (c : Coin) (d a : Word) (S : Word × Nat) (m : Memory) (heap : Memory) : Prop :=
  ∃ z, CacheHolds p H slots B v coins z w under G heap ∧
    ViewStep p H (cacheRoom B v) (s.ranges v ++ G ++ coinBlock d c) [S, (a, 48)] 7 m
      (z.ranges v ++ G) heap ∧
    CoinLeft H a c d (z.ranges v ++ G) heap

/-- The state after the call. -/
abbrev StoreDone (p : Permissions) (H : Heap (Data p)) (B : CoinBase p H) (v : Word)
    (coins : UtxoSet) (s : CacheShape) (w : Word) (under : UtxoSet) (G : List (Word × Nat))
    (o : OutPoint) (c : Coin) (d : Word) (r : Nat → Word) (m : Memory) : State → Prop :=
  Handed H ⟨coreRV64AddCoinBase, r, m⟩ (s.ranges v ++ G ++ coinBlock d c ++
    [(r 2 - 4480#64, 4480), (r 12, 48)]) fun _ out =>
      StoreBack p H coreRV64CacheSlots B v (putCoin coins o c) s w under G c d (r 12)
        (r 2 - 4480#64, 4480) m out

/-- The frame of `AddCoin` has 128 bytes and twelve registers. -/
abbrev storeSaves : List (Nat × Nat) :=
  [(8, 1), (16, 8), (24, 9), (32, 18), (40, 19), (48, 20), (56, 21), (64, 22), (72, 23), (80, 24),
    (88, 25), (96, 26)]

/-- The registers that the function does not use. -/
abbrev storeSame : List Nat := [3, 4, 27]

end BtcLean.Impl.ISA.RV64.Chain
