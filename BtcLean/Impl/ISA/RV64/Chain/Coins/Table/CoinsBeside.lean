import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheCoins

/-!
# The coins of a cache apart from one outpoint

`AddCoin` gives a new coin to the entry of an outpoint. All other entries stay the same. Before the
function writes the coin, the entry can be new, so the cache does not stand for a set of coins.

Checked claims:

* `CacheCoins.beside`: the entries without one of them.
* `CacheCoins.beside_new`: the entries next to a new one.
* `CoinsBeside.put`: the cache with the new coin stands for the set with this coin.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

variable {s z : CacheShape} {coins coins' under : UtxoSet} {x y : Entry} {xs ys es : List Entry}
  {o : OutPoint}

/-- The entries `es` are right for the set `coins`. None of them is for the outpoint `o`. -/
structure CoinsBeside (es : List Entry) (coins under : UtxoSet) (o : OutPoint) : Prop where
  /-- The outpoint has no entry here. -/
  differ : ∀ e ∈ es, e.key ≠ o
  /-- No other function works on an entry. -/
  settled : ∀ e ∈ es, e.lent = false
  /-- The coins of the entries. -/
  here : ∀ e ∈ es, coins.lookup e.key = e.coin
  /-- The coins of the outpoints without an entry. -/
  other : ∀ a, a ≠ o → (∀ e ∈ es, e.key ≠ a) → coins.lookup a = under.lookup a
  /-- The view below has no coin for a fresh entry. -/
  fresh : ∀ e ∈ es, e.fresh = true → under.lookup e.key = none
  /-- It has the same coin as an entry that is not dirty. -/
  clean : ∀ e ∈ es, e.dirty = false → e.coin = under.lookup e.key

/-- The other entries of a cache. -/
theorem CacheCoins.beside (h : CacheCoins s coins under) (once : (s.entries.map Entry.key).Nodup)
    (order : s.entries = xs ++ x :: ys) (key : x.key = o) :
    CoinsBeside (xs ++ ys) coins under o := by
  have old {d : Entry} (mem : d ∈ xs ++ ys) : d ∈ s.entries := by
    rw [order]
    simp only [List.mem_append, List.mem_cons] at mem ⊢
    tauto
  refine ⟨fun d mem => key ▸ keys_differ once order d mem, fun d mem => h.settled d (old mem),
    fun d mem => h.here d (old mem), fun a ne none => h.other a fun d mem => ?_,
    fun d mem => h.fresh d (old mem), fun d mem => h.clean d (old mem)⟩
  rw [order] at mem
  simp only [List.mem_append, List.mem_cons] at mem
  rcases mem with mem | rfl | mem
  · exact none d (by simp [mem])
  · exact key ▸ Ne.symm ne
  · exact none d (by simp [mem])

/-- All entries of a cache, next to a new one. -/
theorem CacheCoins.beside_new (h : CacheCoins s coins under) (same : es.Perm s.entries)
    (none : ∀ e ∈ s.entries, e.key ≠ o) : CoinsBeside es coins under o where
  differ := fun d mem => none d (same.mem_iff.mp mem)
  settled := fun d mem => h.settled d (same.mem_iff.mp mem)
  here := fun d mem => h.here d (same.mem_iff.mp mem)
  other := fun a _ none => h.other a fun d mem => none d (same.mem_iff.mpr mem)
  fresh := fun d mem => h.fresh d (same.mem_iff.mp mem)
  clean := fun d mem => h.clean d (same.mem_iff.mp mem)

/-- The entry `y` has the new coin of the outpoint. -/
theorem CoinsBeside.put (h : CoinsBeside (xs ++ ys) coins under o)
    (entries : z.entries = xs ++ y :: ys) (whole : z.extra = []) (key : y.key = o)
    (settled : y.lent = false) (dirty : y.dirty = true)
    (fresh : y.fresh = true → under.lookup o = none) (coin : coins'.lookup o = y.coin)
    (rest : ∀ a, a ≠ o → coins'.lookup a = coins.lookup a) : CacheCoins z coins' under := by
  have split {d : Entry} (mem : d ∈ z.entries) : d = y ∨ d ∈ xs ++ ys := by
    rw [entries] at mem
    simp only [List.mem_append, List.mem_cons] at mem ⊢
    tauto
  refine ⟨whole, fun d mem => ?_, fun d mem => ?_, fun a none => ?_, fun d mem flag => ?_,
    fun d mem flag => ?_⟩
  · exact (split mem).elim (fun eq => eq ▸ settled) (h.settled d)
  · rcases split mem with rfl | mem
    · rw [key, coin]
    · rw [rest _ (h.differ d mem)]
      exact h.here d mem
  · have ne : a ≠ o := fun eq => none y (by rw [entries]; simp) (key.trans eq.symm)
    rw [rest a ne]
    refine h.other a ne fun d mem => none d ?_
    rw [entries]
    simp only [List.mem_append, List.mem_cons] at mem ⊢
    tauto
  · rcases split mem with rfl | mem
    · rw [key]
      exact fresh flag
    · exact h.fresh d mem flag
  · rcases split mem with rfl | mem
    · rw [dirty] at flag
      simp at flag
    · exact h.clean d mem flag

end BtcLean.Impl.ISA.RV64.Chain
