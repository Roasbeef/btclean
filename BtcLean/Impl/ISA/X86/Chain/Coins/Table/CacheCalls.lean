import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheView
import BtcLean.Impl.ISA.X86.Chain.Coins.AccessProof
import BtcLean.Impl.ISA.X86.Chain.Coins.AddCoin
import BtcLean.Impl.ISA.X86.Chain.Coins.FetchCoin
import BtcLean.Impl.ISA.X86.Chain.Coins.SpendCoin
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AddCoin
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.FetchCoin
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.GetCoin
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.SpendCoin

/-!
# The functions of a coin cache for its callers, on x86-64

The proofs about `CheckTxInputs`, `UpdateCoins` and the other functions that connect a block take
the functions of the view as premises. These theorems give the premises for the machine code of the
cache. The view below may be another cache.

Checked claims:

* `cacheView`: a cache is a view for its callers.
* `cache_fetches`: `FetchCoin` gives the entry of a coin.
* `cache_accesses`: `AccessCoin` gives the coin.
* `cache_spends`: `SpendCoin` takes a coin out of the set.
* `cache_adds`: `AddCoin` puts a coin into the set.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheHolds CoinBase EmptyCoinAt ShortCoins below_head below_less
  cacheRoom cacheRoom_less cacheViewAt coinBlock emptyCoinRange putCoin stackBelow taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {k : Nat} {fs a : Word} {m₀ : Memory}

/-- A cache on top of the views `B`, as its callers see it. -/
abbrev cacheView (B : CoinBase (user p) H) : CoinView p H :=
  cacheViewAt coreAMD64CacheSlots coreAMD64HaveCoinBase rfl emptyCoinAddress B

/-- A part of the stack of a caller, with the return address. -/
theorem return_part {n k : Nat} (fit : k ≤ n) :
    Part (a - BitVec.ofNat 64 k, k + 8) (a - BitVec.ofNat 64 n, n + 8) := by
  have part := below_head (a := a + 8#64) (j := k + 8) (n := n + 8) (by omega)
  have shift : ∀ j : Nat, a + 8#64 - BitVec.ofNat 64 (j + 8) = a - BitVec.ofNat 64 j := by
    intro j
    rw [BitVec.ofNat_add]
    generalize BitVec.ofNat 64 j = x
    bv_omega
  rwa [stackBelow, stackBelow, shift, shift] at part

/-- `FetchCoin` of the cache gives the entry of a coin. -/
theorem cache_fetches (setting : CoinSetting p lib H fs m₀) (gets : GetsCoins B k lib fs m₀)
    (deep : 4360 ≤ k) (round : k % 16 = 8) (fit : k ≤ 65400) (target : Canonical B.code) :
    FetchesCoins (cacheView B) lib fs m₀ := by
  intro r f coins F o m same site
  obtain ⟨F₀, rfl, ⟨short, s, w, under, G, rfl, holds⟩, empty⟩ := site.view
  have low : Part (stackBelow (r 4) (k + 112)) (stackBelow (r 4) 65512) := below_head (by omega)
  have wide : Part (r 4 - BitVec.ofNat 64 (k + 112), k + 120) (r 4 - 65512#64, 65520) :=
    return_part (n := 65512) (by omega)
  have inner : FetchSite p lib H B (r 7) coins s w under G o k fs r m := {
    setting := setting.frozen same
    link := site.link
    df := site.df
    stack := below_less (p := user p) site.stack (by omega) (by omega)
    top := site.top
    stackTaken := taken_part site.taken wide
    deep := deep
    round := round
    holds := holds
    off := fun f mem => (site.off f (.tail _ mem)).mono_right wide
    target := target
    view := rfl
    point := site.point
    still := site.still.imp id fun both => ⟨both.1, fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact both.2 q (List.mem_append_left _ (.tail _ mem))
      · rw [List.mem_singleton.mp mem]
        exact (both.2 _ (List.mem_append_right _ (.head _))).mono wide⟩
    room := site.room }
  refine (leads_fetchCoin (gets.frozen same) inner).mono fun t hold => ?_
  obtain ⟨back, -, z, G', holds', step, found⟩ := hold
  have step := step.parts (T := [stackBelow (r 4) 65512])
    (List.forall_mem_singleton.mpr ⟨_, .head _, low⟩)
  have empty' := empty.through step.through step.spread
    (List.forall_mem_singleton.mpr
      ((site.off _ (.head _)).symm.mono (.head (by omega))))
  have whole := step.front (q := emptyCoinRange emptyCoinAddress)
  refine ⟨back, whole.through.keeps, whole.through, _, whole.spread,
    ⟨_, rfl, ⟨short, z, w, under, G', rfl, holds'⟩, empty'⟩, ?_⟩
  refine found.imp id fun ⟨e, mem, key, at_⟩ => ?_
  have own : Shown (reads p) 8 (e.node, 120) := (holds'.cache.entries e mem).own.toShown
  rw [at_, ← key]
  exact ⟨setting.host.live (a := e.node) (by region),
    holds'.shown short mem fun f inside => .tail _ inside⟩

/-- `AccessCoin` of the cache gives the coin. -/
theorem cache_accesses (setting : CoinSetting p lib H fs m₀) (gets : GetsCoins B k lib fs m₀)
    (deep : 4360 ≤ k) (round : k % 16 = 8) (fit : k ≤ 65400) (target : Canonical B.code) :
    AccessesCoins (cacheView B) lib fs m₀ :=
  accessesCoins setting.host setting.code (cache_fetches setting gets deep round fit target)

/-- `SpendCoin` of the cache takes a coin out of the set. -/
theorem cache_spends (setting : CoinSetting p lib H fs m₀) (gets : GetsCoins B k lib fs m₀)
    (deep : 4360 ≤ k) (round : k % 16 = 8) (fit : k ≤ 65400) (target : Canonical B.code) :
    SpendsCoins (cacheView B) lib fs m₀ := by
  intro r f coins F o c m same site
  obtain ⟨F₀, rfl, ⟨short, s, w, under, G, rfl, holds⟩, empty⟩ := site.view
  have low : Part (stackBelow (r 4) (k + 176)) (stackBelow (r 4) 65576) := below_head (by omega)
  have wide : Part (r 4 - BitVec.ofNat 64 (k + 176), k + 184) (r 4 - 65576#64, 65584) :=
    return_part (n := 65576) (by omega)
  have inner : TakeSite p lib H B (r 7) coins s w under G o c k fs r m := {
    setting := setting.frozen same
    link := site.link
    df := site.df
    stack := below_less (p := user p) site.stack (by omega) (by omega)
    top := site.top
    stackTaken := taken_part site.taken wide
    deep := deep
    round := round
    holds := holds
    off := fun f mem => (site.off f (.tail _ mem)).mono_right wide
    target := target
    view := rfl
    point := site.point
    still := site.still.imp id fun both => ⟨both.1, fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact both.2 q (List.mem_append_left _ (.tail _ mem))
      · rw [List.mem_singleton.mp mem]
        exact (both.2 _ (List.mem_append_right _ (.head _))).mono wide⟩
    room := site.room
    found := site.found
    object := site.object
    objectTaken := site.objectTaken
    apart := fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact site.apart q (List.mem_append_left _ (.tail _ mem))
      · rw [List.mem_singleton.mp mem]
        exact (site.apart _ (List.mem_append_right _ (.head _))).mono wide
    empty := site.empty }
  refine (leads_spendCoin (gets.frozen same) inner).mono fun t hold => ?_
  obtain ⟨back, -, one, z, G', d, holds', step, moved, gap⟩ := hold
  have step := step.parts (T := [stackBelow (r 4) 65576, (r 2, 48)])
    (List.forall_mem_cons.mpr ⟨⟨_, .head _, low⟩,
      List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩⟩)
  have empty' := empty.through step.through step.spread (List.forall_mem_cons.mpr
    ⟨(site.off _ (.head _)).symm.mono (.head (by omega)),
      List.forall_mem_singleton.mpr (site.apart _ (.head _)).symm⟩)
  have whole := step.front (q := emptyCoinRange emptyCoinAddress)
  refine ⟨back, whole.through.keeps, one, whole.through, _, d, whole.spread,
    ⟨_, rfl, ⟨short.erase, z, w, under, G', rfl, holds'⟩, { empty' with
      off := fun f mem => empty'.off f (List.mem_append_left _ mem) }⟩, moved, fun b mem =>
        List.forall_mem_cons.mpr ⟨(empty'.off b (List.mem_append_right _ mem)).symm, gap b mem⟩⟩

/-- `AddCoin` of the cache puts a coin into the set. -/
theorem cache_adds (setting : CoinSetting p lib H fs m₀) :
    AddsCoins (cacheView B) lib fs m₀ := by
  intro r f coins F o c d m same site
  obtain ⟨F₀, rfl, ⟨short, s, w, under, G, rfl, holds⟩, empty⟩ := site.view
  have inner : StoreSite p lib H B (r 7) coins s w under G o c d fs r m := {
    setting := setting.frozen same
    link := site.link
    df := site.df
    stack := site.stack
    top := site.top
    stackTaken := site.taken
    holds := holds
    off := fun f mem => site.off f (.tail _ mem)
    view := rfl
    point := site.point
    still := site.still.imp id fun both => ⟨both.1, fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact both.2 q (List.mem_append_left _ (.tail _ mem))
      · exact both.2 q (List.mem_append_right _ mem)⟩
    room := site.room.imp' (· + B.cost) fun j room => by
      rw [Nat.add_assoc]
      exact room
    object := site.object
    apart := fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact site.apart q (List.mem_append_left _ (.tail _ mem))
      · exact site.apart q (List.mem_append_right _ mem)
    block := fun b here q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact site.block b here q (List.mem_append_left _ (.tail _ mem))
      · exact site.block b here q (List.mem_append_right _ mem)
    small := site.small
    fresh := site.fresh }
  refine (leads_storeCoin inner).mono fun t hold => ?_
  obtain ⟨back, -, z, holds', step, left⟩ := hold
  have step := step.less (d := B.cost + 7) (fun _ _ => cacheRoom_less) (Nat.le_add_left 7 B.cost)
  have more : EmptyCoinAt (user p) H emptyCoinAddress (s.ranges (r 7) ++ G ++ coinBlock d c) m :=
    { empty with off := List.forall_mem_append.mpr ⟨empty.off, fun b mem =>
      (site.block b mem _ (List.mem_append_left _ (.head _))).symm⟩ }
  have empty' := more.through step.through step.spread (List.forall_mem_cons.mpr
    ⟨(site.off _ (.head _)).symm.mono (.head (by omega)),
      List.forall_mem_singleton.mpr (site.apart _ (List.mem_append_left _ (.head _))).symm⟩)
  have whole := step.front (q := emptyCoinRange emptyCoinAddress)
  have short' : ShortCoins (putCoin coins o c) := by
    unfold putCoin
    split
    · rename_i spend
      exact short.insert spend
    · exact short
  refine ⟨back, whole.through.keeps, whole.through, _, whole.spread,
    ⟨_, rfl, ⟨short', z, w, under, G, rfl, holds'⟩, empty'⟩, ?_⟩
  refine left.imp id ?_
  rintro ⟨j, small, long, size, b, mem, ptr, live, off⟩
  exact ⟨j, small, long, size, b, mem, ptr, live,
    List.forall_mem_cons.mpr ⟨site.block b mem _ (List.mem_append_left _ (.head _)), off⟩⟩

end BtcLean.Impl.ISA.X86.Chain
