import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.Site
import BtcLean.Impl.ISA.RV64.Chain.Coins.TempCoin
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.Setting

/-!
# A call of `AddCoin` for a coin cache on x86-64

The caller has an object with a coin. The function moves the coin into the entry of the outpoint.
The test of `possible_overwrite` uses the low byte of ECX.

Checked claims: none, this module has the description only.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheHolds CacheShape CoinBase OutPointAt StoreBack TempCoin
  cacheRoom coinBlock putCoin)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- A call of `AddCoin` for the cache at `v`, the outpoint `o` and the coin `c`, whose script is
at `d`. -/
structure StoreSite (p : Permissions) (lib : Library) (H : Heap (UserData p))
    (B : CoinBase (user p) H) (v : Word) (coins : UtxoSet) (s : CacheShape) (w : Word)
    (under : UtxoSet) (G : List (Word × Nat)) (o : OutPoint) (c : Coin) (d fs : Word)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The code and the libraries. -/
  setting : CoinSetting p lib H fs m
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4504#64, 4504)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack and the return address are in use. -/
  stackTaken : H.Owned m (r 4 - 4504#64) 4512
  /-- The cache. -/
  holds : CacheHolds (user p) H coreAMD64CacheSlots B v coins s w under G m
  /-- The cache and the view below are not on the stack. -/
  off : ∀ f ∈ s.ranges v ++ G, Apart f (r 4 - 4504#64, 4512)
  /-- The address of the cache. -/
  view : r 7 = v
  /-- The outpoint. -/
  point : OutPointAt (user p) (r 6) o m
  /-- The call does not change the outpoint. -/
  still : Fixed (writes p) (r 6, 36) ∨ H.Owned m (r 6) 36 ∧
    ∀ q ∈ s.ranges v ++ G ++ [(r 4 - 4504#64, 4512)], Apart q (r 6, 36)
  /-- There is room for one entry. -/
  room : ∃ j, cacheRoom B v m (j + 7)
  /-- The coin object of the caller. -/
  object : TempCoin (user p) H (r 2) c d m
  /-- The object is apart from the view and from the stack. -/
  apart : ∀ q ∈ s.ranges v ++ G ++ [(r 4 - 4504#64, 4512)], Apart q (r 2, 48)
  /-- So is the block of the script, which is also apart from the object. -/
  block : ∀ b ∈ coinBlock d c, ∀ q ∈ s.ranges v ++ G ++ [(r 4 - 4504#64, 4512), (r 2, 48)],
    Apart q b
  /-- The size of the script fits a signed number of 32 bits. -/
  small : c.output.scriptPubKey.code.val.length + 29 < 2 ^ 31
  /-- The caller allows that a coin is replaced, or there is no coin. -/
  fresh : c.isSpendable = true → (r 1).setWidth 8 ≠ 0#8 ∨ coins.lookup o = none

/-- The state after the call. -/
abbrev StoreDone {p : Permissions} (H : Heap (UserData p)) (B : CoinBase (user p) H) (v : Word)
    (coins : UtxoSet) (s : CacheShape) (w : Word) (under : UtxoSet) (G : List (Word × Nat))
    (o : OutPoint) (c : Coin) (d fs : Word) (r : Nat → Word) (f : Flags) (m : Memory) :
    State → Prop :=
  Handed H ⟨coreAMD64AddCoinBase, r, f, m, fs⟩ (s.ranges v ++ G ++ coinBlock d c ++
    [(r 4 - 4504#64, 4504), (r 2, 48)]) fun _ out =>
      StoreBack (user p) H coreAMD64CacheSlots B v (putCoin coins o c) s w under G c d (r 2)
        (r 4 - 4504#64, 4504) m out

end BtcLean.Impl.ISA.X86.Chain
