import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.Taken
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.FetchCoin.Site

/-!
# A call of `SpendCoin` of a coin cache on x86-64

The caller asks for a coin that the cache or the view below has. The function moves the coin to
the caller's object. The function has a frame of 56 bytes, and `FetchCoin` gets the stack under it.

Checked claims:

* `TakeSite.low`: the part of the stack for the frame.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheHolds CacheShape CoinBase OutPointAt below_head
  below_owned cacheRoom stackBelow)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- A call of `SpendCoin` for the cache at `v` and the outpoint `o`, which has the coin `c`. -/
structure TakeSite (p : Permissions) (lib : Library) (H : Heap (UserData p))
    (B : CoinBase (user p) H) (v : Word) (coins : UtxoSet) (s : CacheShape) (w : Word)
    (under : UtxoSet) (G : List (Word × Nat)) (o : OutPoint) (c : Coin) (k : Nat) (fs : Word)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The code and the libraries. -/
  setting : CoinSetting p lib H fs m
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (stackBelow (r 4) (k + 176))
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack and the return address are in use. -/
  stackTaken : H.Owned m (r 4 - BitVec.ofNat 64 (k + 176)) (k + 184)
  /-- The functions of the table need this much. -/
  deep : 4360 ≤ k
  /-- The stack pointer stays aligned. -/
  round : k % 16 = 8
  /-- The cache. -/
  holds : CacheHolds (user p) H coreAMD64CacheSlots B v coins s w under G m
  /-- The cache and the view below are not on the stack. -/
  off : ∀ f ∈ s.ranges v ++ G, Apart f (r 4 - BitVec.ofNat 64 (k + 176), k + 184)
  /-- The address of `GetCoin` of the view below is canonical. -/
  target : Canonical B.code
  /-- The address of the cache. -/
  view : r 7 = v
  /-- The outpoint. -/
  point : OutPointAt (user p) (r 6) o m
  /-- The call does not change the outpoint. -/
  still : Fixed (writes p) (r 6, 36) ∨ H.Owned m (r 6) 36 ∧
    ∀ q ∈ s.ranges v ++ G ++ [(r 4 - BitVec.ofNat 64 (k + 176), k + 184)], Apart q (r 6, 36)
  /-- There is room for one coin. -/
  room : ∃ j, cacheRoom B v m (j + (B.cost + 7))
  /-- The coin. -/
  found : coins.lookup o = some c
  /-- The program may use the caller's object. -/
  object : Owned (reads p) (writes p) 8 (r 2, 48)
  /-- The object is in use. -/
  objectTaken : H.Owned m (r 2) 48
  /-- It is apart from the view and from the stack. -/
  apart : ∀ q ∈ s.ranges v ++ G ++ [(r 4 - BitVec.ofNat 64 (k + 176), k + 184)], Apart q (r 2, 48)
  /-- Its script is empty. -/
  empty : readLE m (r 2 + 36#64) 4 = 0#64

/-- The state after the call. -/
abbrev TakeDone (p : Permissions) (H : Heap (UserData p)) (B : CoinBase (user p) H) (v : Word)
    (coins : UtxoSet) (s : CacheShape) (w : Word) (under : UtxoSet) (G : List (Word × Nat))
    (o : OutPoint) (c : Coin) (k : Nat) (fs : Word) (r : Nat → Word) (f : Flags) (m : Memory) :
    State → Prop :=
  Handed H ⟨coreAMD64SpendCoinBase, r, f, m, fs⟩
    (s.ranges v ++ G ++ [stackBelow (r 4) (k + 176), (r 2, 48)]) fun q out => q 0 = 1#64 ∧
      RV64.Chain.Taken (user p) H coreAMD64CacheSlots B v (coins.erase o) s w under G c (r 2)
        [stackBelow (r 4) (k + 176), (r 2, 48)] m out

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {v w fs : Word} {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint}
  {c : Coin} {k : Nat} {r : Nat → Word} {m : Memory}

/-- The part of the stack for the frame. -/
theorem TakeSite.low (site : TakeSite p lib H B v coins s w under G o c k fs r m) :
    Owned (reads p) (writes p) 16 (r 4 - 56#64, 56) ∧
      Part (r 4 - 56#64, 56) (stackBelow (r 4) (k + 176)) ∧
      Part (r 4 - 56#64, 64) (r 4 - BitVec.ofNat 64 (k + 176), k + 184) := by
  have deep := site.deep
  have round := site.round
  have own := below_owned (p := user p) site.stack (i := 0) (j := 56) (n := k + 176)
    (by omega) (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at own
  refine ⟨own, below_head (a := r 4) (j := 56) (n := k + 176) (by omega), ?_⟩
  have part := below_head (a := r 4 + 8#64) (j := 64) (n := k + 184) (by omega)
  have one : r 4 + 8#64 - BitVec.ofNat 64 64 = r 4 - 56#64 := by bv_omega
  have two : r 4 + 8#64 - BitVec.ofNat 64 (k + 184) = r 4 - BitVec.ofNat 64 (k + 176) := by
    rw [show k + 184 = k + 176 + 8 from rfl, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 (k + 176) = x
    bv_omega
  rwa [stackBelow, stackBelow, one, two] at part

end BtcLean.Impl.ISA.X86.Chain
