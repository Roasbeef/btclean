import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinView
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheBase

/-!
# A coin cache as the view of its callers

The functions that connect a block know the cache as a `CoinView`. Its ranges are those of the
cache and of the views below, and the static object for a missing coin.

Checked claims:

* `cacheViewAt`, `cacheView`: a cache is a view for its callers.
* `CacheHolds.shown`: the coin object of an entry shows the coin of the set.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {slots : Word × Word} {p : Permissions} {H : Heap (Data p)}
  {B : CoinBase p H} {coins under : UtxoSet}
  {F G S T gone : List (Word × Nat)} {s : CacheShape} {e : Entry} {o : OutPoint} {c : Coin}
  {a d v w : Word} {k : Nat} {m heap : Memory}

/-- The range of the static object for a missing coin at `z`. -/
abbrev emptyCoinRange (z : Word) : Word × Nat := (z, 48)

/-- The static object at `z` stands for a missing coin, and the ranges `F` are apart from
it. -/
structure EmptyCoinAt (p : Permissions) (H : Heap (Data p)) (z : Word) (F : List (Word × Nat))
    (m : Memory) : Prop where
  /-- The program may read the object. -/
  shown : Shown p.readable 8 (emptyCoinRange z)
  /-- The object is in use. -/
  taken : H.Owned m z 48
  /-- The amount. -/
  value : readLE m z 8 = spentValue
  /-- The object is apart from the ranges. -/
  off : ∀ f ∈ F, Apart f (emptyCoinRange z)

/-- The static object after a step of a view. -/
theorem EmptyCoinAt.through {z : Word} (h : EmptyCoinAt p H z F m) {R : Memory → Nat → Prop}
    (step : Through H R F S k m heap) (spread : Spread H m F G)
    (off : ∀ q ∈ S, Apart q (emptyCoinRange z)) :
    EmptyCoinAt p H z G heap := by
  obtain ⟨shown, taken, value, apart⟩ := h
  have copy := step.copy taken (List.forall_mem_append.mpr ⟨apart, off⟩)
  exact ⟨shown, step.owned taken apart,
    (read_copied (copy_head copy (k := 8) (by omega))).trans value, spread.apart taken apart⟩

/-- A step of the caller as a step without a view. -/
theorem Since.apart (h : Since H gone T k m heap) (some : ∀ g ∈ gone, 0 < g.2) :
    Through H H.room gone T k m heap :=
  h.through (fun g mem => ⟨g, mem, .refl⟩) some h.room

/-- The cache at `v` stands for `coins`, and the callers may use the object for a missing coin. -/
def CacheSeen (p : Permissions) (H : Heap (Data p)) (slots : Word × Word) (z : Word)
    (B : CoinBase p H) (v : Word) (coins : UtxoSet) (F : List (Word × Nat)) (m : Memory) : Prop :=
  ∃ F', F = emptyCoinRange z :: F' ∧ CacheStands p H slots B v coins F' m ∧
    EmptyCoinAt p H z F' m

/-- A cache on top of the views `B`, with the virtual functions at `slots` and the static
object for a missing coin at `z`. -/
def cacheViewAt (slots : Word × Word) (haveCoin : Word) (has : slots.2 = haveCoin) (z : Word)
    (B : CoinBase p H) : ViewModel z haveCoin p H where
  holds := CacheSeen p H slots z B
  taken := by
    rintro v coins F m ⟨F', rfl, stands, empty⟩ f mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact empty.taken
    · obtain ⟨-, s, w, under, G, rfl, holds⟩ := stands
      exact (List.mem_append.mp mem).elim (holds.cache.all_taken f) (B.taken holds.base f)
  after := by
    rintro v coins F gone T k m heap ⟨F', rfl, stands, empty⟩ step same some off
    have next := step.apart some
    obtain ⟨short, s, w, under, G, rfl, holds⟩ := stands
    refine ⟨_, rfl, ⟨short, s, w, under, G, rfl, holds.after next same fun q mem f inside =>
      off q mem f (.tail _ inside)⟩, ?_⟩
    have clear := fun q mem => off q mem _ (.head _)
    have copy := next.copy empty.taken clear
    exact { empty with
      taken := next.owned empty.taken fun q mem => clear q (List.mem_append_left _ mem)
      value := (read_copied (copy_head copy (k := 8) (by omega))).trans empty.value }
  room := cacheRoom B
  room_less := fun _ room => cacheRoom_less room
  room_heap := cacheRoom_heap
  room_after := by
    rintro v coins F gone T k m heap ⟨F', rfl, stands, -⟩ step same some off
    obtain ⟨-, s, w, under, G, rfl, holds⟩ := stands
    exact holds.room_after (step.apart some) same fun q mem f inside => off q mem f (.tail _ inside)
  empty := by
    rintro v coins F m ⟨F', rfl, -, empty⟩
    exact ⟨⟨_, .head _, .refl⟩, empty.shown, empty.taken, empty.value⟩
  virtual := by
    rintro v coins F m ⟨F', rfl, ⟨-, s, w, under, G, rfl, holds⟩, -⟩
    obtain ⟨shown, -, -, have_⟩ := holds.virtual
    have object := holds.cache.object.toShown
    exact ⟨_, by region, rfl, by region, have_.trans has⟩
  cost := B.cost + 7

/-- A cache on top of the views `B`. -/
abbrev cacheView (B : CoinBase p H) : CoinView p H :=
  cacheViewAt coreRV64CacheSlots coreRV64HaveCoinBase rfl emptyCoinAddress B

/-- A coin object of the program as a coin object of the view. -/
theorem TempCoin.coinAt (h : TempCoin p H a c d m)
    (few : c.output.scriptPubKey.code.val.length ≤ coinScriptLimit) : CoinAt p H a c d m := by
  obtain ⟨object, taken, value, unspent, script, valid, origin, high⟩ := h
  have small : c.output.scriptPubKey.code.val.length < 2 ^ 30 :=
    Nat.lt_of_le_of_lt few (by decide)
  refine ⟨object.toShown, taken, value, unspent, ?_, origin, high⟩
  have part : Part (a + 8#64, 32) (a, 48) := part_slice (o := 8) (by omega)
  have inner : Shown p.readable 8 (a + 8#64, 32) := by
    have := object.toShown
    region
  obtain ⟨size, place, wrap, same⟩ := script
  rcases place with ⟨short, rfl⟩ | ⟨long, ptr, own, live⟩
  · have text : Part (a + 8#64, c.output.scriptPubKey.code.val.length) (a, 48) :=
      part_slice (o := 8) (by omega)
    rw [ite_eq_left short] at size
    exact ⟨inner, taken_part taken part, shown_slice object.toShown (o := 8) (by omega),
      taken_part taken text, small, wrap, .inl ⟨size, short, rfl⟩, same⟩
  · rw [ite_eq_right (by omega)] at size
    exact ⟨inner, taken_part taken part, own.toShown, Heap.block_owned live, small, wrap,
      .inr ⟨size, ptr⟩, same⟩

/-- A cell of the pool lies in a range of the cache. -/
theorem CacheAt.node_part (h : CacheAt p H v s m) (mem : e ∈ s.entries) :
    ∃ f ∈ s.ranges v, Part e.range f := by
  obtain ⟨f, inside, piece⟩ := h.pooled.inside _ (CacheShape.range_mem mem)
  exact ⟨f, .tail _ (List.mem_append_left _ (List.mem_append_right _ inside)),
    piece.part⟩

/-- The object of an entry shows the coin of the set. -/
theorem CacheHolds.shown (h : CacheHolds p H slots B v coins s w under G m)
    (short : ShortCoins coins)
    (mem : e ∈ s.entries) (all : ∀ f ∈ s.ranges v ++ G, f ∈ F) :
    CoinShown p H F (e.node + 72#64) (coins.lookup e.key) m := by
  have entry := h.cache.entries e mem
  obtain ⟨f, inside, part⟩ := h.cache.node_part mem
  have here : f ∈ F := all f (List.mem_append_left _ inside)
  have object : Part (e.node + 72#64, 48) e.range := part_slice (o := 72) (by omega)
  refine ⟨⟨f, here, object.trans part⟩, ?_⟩
  have means := h.means.here e mem
  have coin := entry.coin
  unfold EntryCoin at coin
  split at coin
  · rename_i none
    rw [means, none]
    obtain ⟨value, -⟩ := coin.resolve_left (by simp [h.means.settled e mem])
    have own := entry.own.toShown
    exact ⟨by region, taken_part entry.taken object, value⟩
  · rename_i c some
    rw [means, some]
    refine ⟨e.place, coin.coinAt (short _ c (means.trans some)), ?_⟩
    rcases coin.script.place with ⟨few, eq⟩ | ⟨long, -⟩
    · rw [eq, BitVec.add_assoc]
      exact ⟨f, here, (part_slice (o := 80) (by omega)).trans part⟩
    · refine ⟨_, all _ (List.mem_append_left _ (.tail _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, mem, ?_⟩))))), .refl⟩
      rw [Entry.blocks, some]
      exact mem_block.mpr ⟨long, rfl⟩

end BtcLean.Impl.ISA.RV64.Chain
