import BtcLean.Chainstate.UtxoSet
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheRenew

/-!
# The coins that a cache stands for

A cache stands for the coins of the view below it with the changes that its entries have. An
entry without a coin stands for a spent coin.

Checked claims:

* `CacheCoins.added`: a new entry with the coin of the view below does not change the set.
* `CacheCoins.renewed`, `CacheCoins.dropped`: a changed entry, and a cache without an entry.
* `CacheCoins.absent`: an outpoint without an entry has the coin of the view below.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

/-- The cache with the shape `s` stands for `coins` if the view below stands for `under`. -/
structure CacheCoins (s : CacheShape) (coins under : UtxoSet) : Prop where
  /-- Every cell of the pool holds an entry. -/
  whole : s.extra = []
  /-- No other function works on an entry. -/
  settled : ∀ e ∈ s.entries, e.lent = false
  /-- The coins of the entries. -/
  here : ∀ e ∈ s.entries, coins.lookup e.key = e.coin
  /-- The other coins. -/
  other : ∀ o, (∀ e ∈ s.entries, e.key ≠ o) → coins.lookup o = under.lookup o
  /-- The view below has no coin for a fresh entry. -/
  fresh : ∀ e ∈ s.entries, e.fresh = true → under.lookup e.key = none
  /-- It has the same coin as an entry that is not dirty. -/
  clean : ∀ e ∈ s.entries, e.dirty = false → e.coin = under.lookup e.key

variable {s z : CacheShape} {coins under : UtxoSet} {e : Entry} {o : OutPoint}

/-- An outpoint without an entry has the coin of the view below. -/
theorem CacheCoins.absent (h : CacheCoins s coins under) (none : ∀ e ∈ s.entries, e.key ≠ o) :
    coins.lookup o = under.lookup o := h.other o none

/-- The order of the entries does not matter. -/
theorem CacheCoins.order (h : CacheCoins s coins under) (same : z.entries.Perm s.entries)
    (whole : z.extra = []) : CacheCoins z coins under where
  whole := whole
  settled := fun e mem => h.settled e (same.mem_iff.mp mem)
  here := fun e mem => h.here e (same.mem_iff.mp mem)
  other := fun o none => h.other o fun e mem => none e (same.mem_iff.mpr mem)
  fresh := fun e mem => h.fresh e (same.mem_iff.mp mem)
  clean := fun e mem => h.clean e (same.mem_iff.mp mem)

/-- A new entry with the coin of the view below. -/
theorem CacheCoins.added (h : CacheCoins s coins under)
    (order : z.entries.Perm (e :: s.entries)) (whole : z.extra = [])
    (settled : e.lent = false) (coin : e.coin = under.lookup e.key) (plain : e.fresh = false)
    (none : ∀ d ∈ s.entries, d.key ≠ e.key) : CacheCoins z coins under := by
  have split {d : Entry} (mem : d ∈ z.entries) : d = e ∨ d ∈ s.entries :=
    List.mem_cons.mp (order.mem_iff.mp mem)
  have mine : coins.lookup e.key = under.lookup e.key := h.absent none
  refine ⟨whole, fun d mem => ?_, fun d mem => ?_, fun o none => ?_, fun d mem flag => ?_,
    fun d mem flag => ?_⟩
  · rcases split mem with rfl | mem
    · exact settled
    · exact h.settled d mem
  · rcases split mem with rfl | mem
    · exact mine.trans coin.symm
    · exact h.here d mem
  · exact h.other o fun d mem => none d (order.mem_iff.mpr (.tail _ mem))
  · rcases split mem with rfl | mem
    · rw [plain] at flag
      simp at flag
    · exact h.fresh d mem flag
  · rcases split mem with rfl | mem
    · exact coin
    · exact h.clean d mem flag

variable {coins' : UtxoSet} {x y : Entry} {xs ys : List Entry}

/-- The other entries have other outpoints. -/
theorem keys_differ (once : (s.entries.map Entry.key).Nodup) (order : s.entries = xs ++ x :: ys) :
    ∀ d ∈ xs ++ ys, d.key ≠ x.key := fun d mem eq => by
  rw [order, List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons,
    ← List.map_append] at once
  exact once.1 (eq ▸ List.mem_map_of_mem mem)

/-- A new version of the entry `x` with a new coin. -/
theorem CacheCoins.renewed (h : CacheCoins s coins under)
    (once : (s.entries.map Entry.key).Nodup) (order : s.entries = xs ++ x :: ys)
    (entries : z.entries = xs ++ y :: ys) (whole : z.extra = []) (key : y.key = x.key)
    (settled : y.lent = false) (dirty : y.dirty = true)
    (fresh : y.fresh = true → under.lookup x.key = none) (coin : coins'.lookup x.key = y.coin)
    (rest : ∀ o, o ≠ x.key → coins'.lookup o = coins.lookup o) : CacheCoins z coins' under := by
  have differ := keys_differ once order
  have split {d : Entry} (mem : d ∈ z.entries) : d = y ∨ d ∈ xs ++ ys := by
    rw [entries] at mem
    simp only [List.mem_append, List.mem_cons] at mem ⊢
    tauto
  have old {d : Entry} (mem : d ∈ xs ++ ys) : d ∈ s.entries := by
    rw [order]
    simp only [List.mem_append, List.mem_cons] at mem ⊢
    tauto
  refine ⟨whole, fun d mem => ?_, fun d mem => ?_, fun o none => ?_, fun d mem flag => ?_,
    fun d mem flag => ?_⟩
  · rcases split mem with rfl | mem
    · exact settled
    · exact h.settled d (old mem)
  · rcases split mem with rfl | mem
    · rw [key, coin]
    · rw [rest _ (differ d mem)]
      exact h.here d (old mem)
  · have ne : o ≠ x.key := fun eq => none y (by rw [entries]; simp) (key.trans eq.symm)
    rw [rest o ne]
    refine h.other o fun d mem => ?_
    rw [order] at mem
    simp only [List.mem_append, List.mem_cons] at mem
    rcases mem with mem | rfl | mem
    · exact none d (by simp [entries, mem])
    · exact ne.symm
    · exact none d (by simp [entries, mem])
  · rcases split mem with rfl | mem
    · rw [key]
      exact fresh flag
    · exact h.fresh d (old mem) flag
  · rcases split mem with rfl | mem
    · rw [dirty] at flag
      simp at flag
    · exact h.clean d (old mem) flag

/-- The cache without the entry `x`, for whose outpoint the view below has no coin. -/
theorem CacheCoins.dropped (h : CacheCoins s coins under)
    (once : (s.entries.map Entry.key).Nodup) (order : s.entries = xs ++ x :: ys)
    (entries : z.entries = xs ++ ys) (whole : z.extra = []) (fresh : under.lookup x.key = none)
    (coin : coins'.lookup x.key = none)
    (rest : ∀ o, o ≠ x.key → coins'.lookup o = coins.lookup o) : CacheCoins z coins' under := by
  have differ := keys_differ once order
  have old {d : Entry} (mem : d ∈ z.entries) : d ∈ s.entries := by
    rw [entries] at mem
    rw [order]
    simp only [List.mem_append, List.mem_cons] at mem ⊢
    tauto
  refine ⟨whole, fun d mem => h.settled d (old mem), fun d mem => ?_, fun o none => ?_,
    fun d mem => h.fresh d (old mem), fun d mem => h.clean d (old mem)⟩
  · rw [rest _ (differ d (entries ▸ mem))]
    exact h.here d (old mem)
  · by_cases eq : o = x.key
    · rw [eq, coin, fresh]
    · rw [rest o eq]
      refine h.other o fun d mem => ?_
      rw [order] at mem
      simp only [List.mem_append, List.mem_cons] at mem
      rcases mem with mem | rfl | mem
      · exact none d (by simp [entries, mem])
      · exact Ne.symm eq
      · exact none d (by simp [entries, mem])

end BtcLean.Impl.ISA.RV64.Chain
