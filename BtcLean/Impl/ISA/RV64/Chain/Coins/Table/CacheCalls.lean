import BtcLean.Impl.ISA.RV64.Chain.Coins.AccessProof
import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoin
import BtcLean.Impl.ISA.RV64.Chain.Coins.FetchCoin
import BtcLean.Impl.ISA.RV64.Chain.Coins.SpendCoin
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheView
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FetchCoin
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.SpendCoin

/-!
# The functions of a coin cache for its callers

The proofs about `CheckTxInputs`, `UpdateCoins` and the other functions that connect a block take
the functions of the view as premises. These theorems give the premises for the machine code of the
cache. The view below may be another cache.

Checked claims:

* `cache_fetches`: `FetchCoin` gives the entry of a coin.
* `cache_accesses`: `AccessCoin` gives the coin.
* `cache_spends`: `SpendCoin` takes a coin out of the set.
* `cache_adds`: `AddCoin` puts a coin into the set.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {B : CoinBase p H}
  {F F' S : List (Word × Nat)} {R : Memory → Nat → Prop} {q : Word × Nat} {k n c : Nat}
  {a cell : Word} {coins : UtxoSet} {o : OutPoint} {m m₀ heap : Memory}

/-- One more range in front of those of the view, which does not change. -/
theorem ViewStep.front (h : ViewStep p H R F S c m F' heap) :
    ViewStep p H R (q :: F) S c m (q :: F') heap where
  through := h.through.view (fun f mem => ⟨f, .tail _ mem, .refl⟩)
    fun q mem => ⟨q, List.mem_append_right _ mem, .refl⟩
  spread := fun x own out => by
    have out := outside_iff.mp out
    refine outside_iff.mpr fun f mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact out _ (.head _)
    · exact outside_iff.mp (h.spread x own (outside_iff.mpr fun g at_ => out g (.tail _ at_))) f mem
  still := h.still

/-- The lower part of the stack is enough. -/
theorem below_less (own : Owned p.readable p.writable 16 (stackBelow a n)) (fit : k ≤ n)
    (round : (n - k) % 16 = 0) : Owned p.readable p.writable 16 (stackBelow a k) := by
  have := below_owned own (i := 0) (j := k) (by omega) (by omega)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at this

/-- `FetchCoin` of the cache gives the entry of a coin. -/
theorem cache_fetches (setting : CoinSetting p lib H cell m₀) (gets : GetsCoins B k lib m₀)
    (deep : 4352 ≤ k) (round : k % 16 = 0) (fit : k ≤ 65408) :
    FetchesCoins (cacheView B) lib m₀ := by
  intro r coins F o m same site
  obtain ⟨F₀, rfl, ⟨short, s, w, under, G, rfl, holds⟩, empty⟩ := site.view
  have low : Part (stackBelow (r 2) (k + 96)) (stackBelow (r 2) 65504) := below_head (by omega)
  have inner : FetchSite p lib H B (r 10) coins s w under G o k cell r m := {
    setting := setting.frozen same
    link := site.link
    stack := below_less site.stack (by omega) (by omega)
    stackTaken := taken_part site.taken low
    deep := deep
    round := round
    holds := holds
    off := fun f mem => (site.off f (.tail _ mem)).mono_right low
    view := rfl
    point := site.point
    still := site.still.imp id fun both => ⟨both.1, fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact both.2 q (.tail _ (List.mem_append_left _ mem))
      · rw [List.mem_singleton.mp mem]
        exact (both.2 _ (List.mem_append_right _ (.head _))).mono low⟩
    room := site.room }
  refine (leads_fetchCoin (gets.frozen same) inner).mono fun t hold => ?_
  obtain ⟨back, -, z, G', holds', step, found⟩ := hold
  have step := step.parts (T := [stackBelow (r 2) 65504])
    (List.forall_mem_singleton.mpr ⟨_, .head _, low⟩)
  have empty' := empty.through step.through step.spread
    (List.forall_mem_singleton.mpr (site.off _ (.head _)).symm)
  have whole := step.front (q := emptyCoinRange)
  refine ⟨back, whole.through.keeps, whole.through, _, whole.spread,
    ⟨_, rfl, ⟨short, z, w, under, G', rfl, holds'⟩, empty'⟩, ?_⟩
  refine found.imp id fun ⟨e, mem, key, at_⟩ => ?_
  have own := (holds'.cache.entries e mem).own.toShown
  rw [at_, ← key]
  exact ⟨setting.host.live (a := e.node) (by region),
    holds'.shown short mem fun f inside => .tail _ inside⟩

/-- `AccessCoin` of the cache gives the coin. -/
theorem cache_accesses (setting : CoinSetting p lib H cell m₀) (gets : GetsCoins B k lib m₀)
    (deep : 4352 ≤ k) (round : k % 16 = 0) (fit : k ≤ 65408) :
    AccessesCoins (cacheView B) lib m₀ :=
  accessesCoins setting.host setting.code (cache_fetches setting gets deep round fit)

/-- `SpendCoin` of the cache takes a coin out of the set. -/
theorem cache_spends (setting : CoinSetting p lib H cell m₀) (gets : GetsCoins B k lib m₀)
    (deep : 4352 ≤ k) (round : k % 16 = 0) (fit : k ≤ 65408) :
    SpendsCoins (cacheView B) lib m₀ := by
  intro r coins F o c m same site
  obtain ⟨F₀, rfl, ⟨short, s, w, under, G, rfl, holds⟩, empty⟩ := site.view
  have low : Part (stackBelow (r 2) (k + 160)) (stackBelow (r 2) 65568) := below_head (by omega)
  have inner : TakeSite p lib H B (r 10) coins s w under G o c k cell r m := {
    setting := setting.frozen same
    link := site.link
    stack := below_less site.stack (by omega) (by omega)
    stackTaken := taken_part site.taken low
    deep := deep
    round := round
    holds := holds
    off := fun f mem => (site.off f (.tail _ mem)).mono_right low
    view := rfl
    point := site.point
    still := site.still.imp id fun both => ⟨both.1, fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact both.2 q (.tail _ (List.mem_append_left _ mem))
      · rw [List.mem_singleton.mp mem]
        exact (both.2 _ (List.mem_append_right _ (.head _))).mono low⟩
    room := site.room
    found := site.found
    object := site.object
    objectTaken := site.objectTaken
    apart := fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact site.apart q (.tail _ (List.mem_append_left _ mem))
      · rw [List.mem_singleton.mp mem]
        exact (site.apart _ (List.mem_append_right _ (.head _))).mono low
    empty := site.empty }
  refine (leads_spendCoin (gets.frozen same) inner).mono fun t hold => ?_
  obtain ⟨back, -, one, z, G', d, holds', step, moved, gap⟩ := hold
  have step := step.parts (T := [stackBelow (r 2) 65568, (r 12, 48)])
    (List.forall_mem_cons.mpr ⟨⟨_, .head _, low⟩,
      List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩⟩)
  have empty' := empty.through step.through step.spread (List.forall_mem_cons.mpr
    ⟨(site.off _ (.head _)).symm, List.forall_mem_singleton.mpr (site.apart _ (.head _)).symm⟩)
  have whole := step.front (q := emptyCoinRange)
  refine ⟨back, whole.through.keeps, one, whole.through, _, d, whole.spread,
    ⟨_, rfl, ⟨short.erase, z, w, under, G', rfl, holds'⟩, { empty' with
      off := fun f mem => empty'.off f (List.mem_append_left _ mem) }⟩, moved, fun b mem =>
        List.forall_mem_cons.mpr ⟨(empty'.off b (List.mem_append_right _ mem)).symm, gap b mem⟩⟩

/-- `AddCoin` of the cache puts a coin into the set. -/
theorem cache_adds (setting : CoinSetting p lib H cell m₀) :
    AddsCoins (cacheView B) lib m₀ := by
  intro r coins F o c d m same site
  obtain ⟨F₀, rfl, ⟨short, s, w, under, G, rfl, holds⟩, empty⟩ := site.view
  have low : Part (stackBelow (r 2) 4480) (stackBelow (r 2) 16384) := below_head (by omega)
  have inner : StoreSite p lib H B (r 10) coins s w under G o c d cell r m := {
    setting := setting.frozen same
    link := site.link
    stack := below_less site.stack (by omega) (by omega)
    stackTaken := taken_part site.taken low
    holds := holds
    off := fun f mem => ((site.off f (.tail _ mem)).mono_right low).symm
    view := rfl
    point := site.point
    still := site.still.imp id fun both => ⟨both.1, fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact both.2 q (.tail _ (List.mem_append_left _ mem))
      · rw [List.mem_singleton.mp mem]
        exact (both.2 _ (List.mem_append_right _ (.head _))).mono low⟩
    room := site.room.imp' (· + B.cost) fun j room => by
      rw [Nat.add_assoc]
      exact room
    object := site.object
    apart := fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact site.apart q (.tail _ (List.mem_append_left _ mem))
      · rw [List.mem_singleton.mp mem]
        exact (site.apart _ (List.mem_append_right _ (.head _))).mono low
    block := fun b here q mem => by
      have all := site.block b here
      rcases List.mem_append.mp mem with mem | mem
      · exact all q (.tail _ (List.mem_append_left _ mem))
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact (all _ (List.mem_append_right _ (.head _))).mono low
        · exact all q (List.mem_append_right _ (.tail _ mem))
    small := site.small
    fresh := site.fresh }
  refine (leads_storeCoin inner).mono fun t hold => ?_
  obtain ⟨back, -, z, holds', step, left⟩ := hold
  have step := (step.parts (T := [stackBelow (r 2) 16384, (r 12, 48)])
    (List.forall_mem_cons.mpr ⟨⟨_, .head _, low⟩,
      List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩⟩)).less
        (fun _ _ => cacheRoom_less) (Nat.le_add_left 7 B.cost)
  have more : EmptyCoinAt p H (s.ranges (r 10) ++ G ++ coinBlock d c) m := { empty with
    off := List.forall_mem_append.mpr ⟨empty.off, fun b mem =>
      (site.block b mem _ (.head _)).symm⟩ }
  have empty' := more.through step.through step.spread (List.forall_mem_cons.mpr
    ⟨(site.off _ (.head _)).symm, List.forall_mem_singleton.mpr (site.apart _ (.head _)).symm⟩)
  have whole := step.front (q := emptyCoinRange)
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
    List.forall_mem_cons.mpr ⟨site.block b mem _ (.head _), off⟩⟩

end BtcLean.Impl.ISA.RV64.Chain
