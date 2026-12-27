import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheHolds
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FetchCoin.Site
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.Setting

/-!
# A call of `FetchCoin` of a coin cache on x86-64

The function looks for an outpoint in the cache and asks the view below if the cache has no entry
for it. The function has a frame of 104 bytes. The view below gets `k` bytes of stack under the
frame and under the return address of its call.

Checked claims:

* `FetchSite.near`: the stack for the functions of the table.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheHolds CacheShape CoinBase OutPointAt below_head
  below_owned cacheRoom fixed_apart stackBelow taken_part)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A call of `FetchCoin` for the cache at `v` and the outpoint `o`. -/
structure FetchSite (p : Permissions) (lib : Library) (H : Heap (UserData p))
    (B : CoinBase (user p) H) (v : Word) (coins : UtxoSet) (s : CacheShape) (w : Word)
    (under : UtxoSet) (G : List (Word × Nat)) (o : OutPoint) (k : Nat) (fs : Word)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The code and the libraries. -/
  setting : CoinSetting p lib H fs m
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (stackBelow (r 4) (k + 112))
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack and the return address are in use. -/
  stackTaken : H.Owned m (r 4 - BitVec.ofNat 64 (k + 112)) (k + 120)
  /-- The functions of the table need this much. -/
  deep : 4360 ≤ k
  /-- The stack pointer stays aligned. -/
  round : k % 16 = 8
  /-- The cache. -/
  holds : CacheHolds (user p) H coreAMD64CacheSlots B v coins s w under G m
  /-- The cache and the view below are not on the stack. -/
  off : ∀ f ∈ s.ranges v ++ G, Apart f (r 4 - BitVec.ofNat 64 (k + 112), k + 120)
  /-- The address of `GetCoin` of the view below is canonical. -/
  target : Canonical B.code
  /-- The address of the cache. -/
  view : r 7 = v
  /-- The outpoint. -/
  point : OutPointAt (user p) (r 6) o m
  /-- The call does not change the outpoint. -/
  still : Fixed (writes p) (r 6, 36) ∨ H.Owned m (r 6) 36 ∧
    ∀ q ∈ s.ranges v ++ G ++ [(r 4 - BitVec.ofNat 64 (k + 112), k + 120)], Apart q (r 6, 36)
  /-- There is room for one coin. -/
  room : ∃ j, cacheRoom B v m (j + (B.cost + 7))

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {v w fs : Word} {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint}
  {k : Nat} {r u q : Nat → Word} {m heap out : Memory}

/-- The stack for the functions of the table is a part of the stack. -/
theorem FetchSite.nearPart (site : FetchSite p lib H B v coins s w under G o k fs r m) :
    Part (r 4 - 4472#64, 4480) (r 4 - BitVec.ofNat 64 (k + 112), k + 120) := by
  have deep := site.deep
  have part := below_head (a := r 4 + 8#64) (j := 4480) (n := k + 120) (by omega)
  have one : r 4 + 8#64 - BitVec.ofNat 64 4480 = r 4 - 4472#64 := by bv_omega
  have two : r 4 + 8#64 - BitVec.ofNat 64 (k + 120) = r 4 - BitVec.ofNat 64 (k + 112) := by
    rw [show k + 120 = k + 112 + 8 from rfl, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 (k + 112) = x
    bv_omega
  rwa [stackBelow, stackBelow, one, two] at part

/-- The stack for the functions of the table. -/
theorem FetchSite.near (site : FetchSite p lib H B v coins s w under G o k fs r m) :
    Owned (reads p) (writes p) 16 (r 4 - 4472#64, 4472) ∧ H.Owned m (r 4 - 4472#64) 4480 ∧
      ∀ f ∈ s.ranges v ++ G, Apart f (r 4 - 4472#64, 4480) := by
  have deep := site.deep
  have round := site.round
  have part := site.nearPart
  have own := below_owned (p := user p) site.stack (i := 0) (j := 4472) (n := k + 112)
    (by omega) (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at own
  exact ⟨own, taken_part site.stackTaken part, fun f mem => (site.off f mem).mono_right part⟩

/-- The outpoint is not on the stack. -/
theorem FetchSite.pointOff (site : FetchSite p lib H B v coins s w under G o k fs r m) :
    Apart (stackBelow (r 4) (k + 112)) (r 6, 36) :=
  site.still.elim (fixed_apart (p := user p) site.stack) fun both =>
    (both.2 (r 4 - BitVec.ofNat 64 (k + 112), k + 120) (by simp)).mono (.head (by omega))

end BtcLean.Impl.ISA.X86.Chain
