import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheBase
import BtcLean.Impl.ISA.X86.Chain.Coins.GetCoin
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.FetchCoin.Site
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.Setting

/-!
# A call of `GetCoin` of a cache on x86-64

A cache has the function `GetCoin`, so it can be the view below another cache. The function has a
frame of 88 bytes, and `FetchCoin` gets the stack under it.

Checked claims:

* `cacheBase`: a cache is a view that another cache can be on.
* `GiveSite.low`: the part of the stack for the frame.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheHolds CoinBase Entry ViewStep below_head below_owned
  cacheRoom stackBelow)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- A cache on top of the views `B`, on x86-64. -/
abbrev cacheBase {p : Permissions} {H : Heap (UserData p)} (B : CoinBase (user p) H) :
    CoinBase (user p) H :=
  RV64.Chain.cacheBaseAt coreAMD64CacheSlots coreAMD64CacheGetCoinBase (by decide) rfl B

/-- A call of `GetCoin` for a cache. -/
structure GiveSite (p : Permissions) (lib : Library) (H : Heap (UserData p))
    (B : CoinBase (user p) H) (coins : UtxoSet) (F : List (Word × Nat)) (o : OutPoint) (k : Nat)
    (fs : Word) (r : Nat → Word) (m : Memory) : Prop
    extends GetSite (cacheBase B) (k + 208) r coins F o m where
  /-- The code and the libraries. -/
  setting : CoinSetting p lib H fs m
  /-- The functions of the table need this much. -/
  deep : 4360 ≤ k
  /-- The stack pointer stays aligned. -/
  round : k % 16 = 8
  /-- The address of `GetCoin` of the view below is canonical. -/
  target : Canonical B.code

/-- `FetchCoin` has returned: RAX holds the entry, or the null address. -/
def GiveStarted (p : Permissions) (H : Heap (UserData p)) (B : CoinBase (user p) H)
    (coins : UtxoSet) (F : List (Word × Nat)) (o : OutPoint) (k : Nat) (r : Nat → Word)
    (m : Memory) (a : Word) (heap : Memory) : Prop :=
  ∃ z w under G, CacheHolds (user p) H coreAMD64CacheSlots B (r 7) coins z w under G heap ∧
    ViewStep (user p) H (cacheRoom B (r 7)) F [stackBelow (r 4) (k + 208)] (B.cost + 7) m
      (z.ranges (r 7) ++ G) heap ∧
    (a = 0#64 ∧ coins.lookup o = none ∨ ∃ e ∈ z.entries, e.key = o ∧ a = e.node)

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {coins : UtxoSet} {F : List (Word × Nat)} {o : OutPoint} {k : Nat} {fs : Word}
  {r : Nat → Word} {m : Memory}

/-- The part of the stack for the frame. -/
theorem GiveSite.low (site : GiveSite p lib H B coins F o k fs r m) :
    Owned (reads p) (writes p) 16 (r 4 - 104#64, 104) ∧
      Part (r 4 - 104#64, 104) (stackBelow (r 4) (k + 208)) ∧
      Part (r 4 - 104#64, 112) (r 4 - BitVec.ofNat 64 (k + 208), k + 216) := by
  have deep := site.deep
  have round := site.round
  have own := below_owned (p := user p) site.stack (i := 0) (j := 104) (n := k + 208)
    (by omega) (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at own
  refine ⟨own, below_head (a := r 4) (j := 104) (n := k + 208) (by omega), ?_⟩
  have part := below_head (a := r 4 + 8#64) (j := 112) (n := k + 216) (by omega)
  have one : r 4 + 8#64 - BitVec.ofNat 64 112 = r 4 - 104#64 := by bv_omega
  have two : r 4 + 8#64 - BitVec.ofNat 64 (k + 216) = r 4 - BitVec.ofNat 64 (k + 208) := by
    rw [show k + 216 = k + 208 + 8 from rfl, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 (k + 208) = x
    bv_omega
  rwa [stackBelow, stackBelow, one, two] at part

end BtcLean.Impl.ISA.X86.Chain
