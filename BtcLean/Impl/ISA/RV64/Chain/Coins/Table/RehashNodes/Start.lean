import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.RehashNodes.Relinking

/-!
# The start of the function that enlarges the table of a coin cache on RV64

Checked claims:

* `rehashOpen`: the function has saved its registers and calls the function for the new array.
* `rehashStart`: the function has a new array of empty buckets, and no entry is in it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {v b cell P : Word}
  {s : CacheShape} {n : Nat} {name : Word → OutPoint} {r u w : Nat → Word}
  {m mid heap out : Memory} {cells free : List (Word × Nat)} {rest : Word × Nat}
  {links chunks S : List (Word × Nat)} {c : Nat}

/-- An array that the function gets after another step. -/
theorem ArrayHolds.before (step : Since H [] S c m mid)
    (h : ArrayHolds p H P cells free rest links chunks n mid b heap) :
    ArrayHolds p H P cells free rest links chunks n m b heap := by
  obtain ⟨own, taken, origin, place⟩ := h
  refine ⟨own, taken, origin.imp_right (Unused.since step), place.imp ?_ ?_⟩
  · rintro ⟨few, free', rest', links', chunks', now, spread⟩
    exact ⟨few, free', rest', links', chunks', now, fun x mine out =>
      spread x (step.used x mine (by simp [Outside])) out⟩
  · rintro ⟨many, now, live, nonzero, new⟩
    exact ⟨many, now, live, nonzero, new.since step⟩

set_option maxRecDepth 65536 in
/-- The entry of the function. -/
theorem rehashOpen (site : CacheRehashSite p lib H v s n cell r m) :
    Leads p lib ⟨coreRV64RehashNodesBase, r, m⟩
      (Reached (coreRV64RehashNodesBase + 52#64) fun u heap =>
        CacheRehashFrame p lib H cell [] 0 r u m heap ∧ Changes [(r 2 - 4256#64, 4256)] m heap ∧
          u 10 = v + 384#64 ∧ u 11 = BitVec.ofNat 64 n ∧ u 18 = v + 368#64 ∧
          u 20 = BitVec.ofNat 64 n ∧ u 23 = cell) := by
  obtain ⟨setting, link, stack, taken, cache, off, table, count, many, few, room⟩ := site
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id setting.host
  have other : ¬BitVec.ofNat 64 n = 1#64 := fun eq => by
    have := congrArg BitVec.toNat eq
    rw [toNat_small (by omega)] at this
    simp at this
    omega
  have start := fun _ : Unit => setting
  have code' := setting.code .rehashNodes
  rv_run code' 48 260
  refine leads_branch (fun eq => absurd eq other) fun _ => ?_
  rv_run code' 52
  refine leads_pause (known := fun out => Changes [(r 2 - 4256#64, 4256)] m out ∧
    SavedAt r out [(8, 1), (16, 8), (24, 9), (32, 18), (40, 19), (48, 20), (56, 21), (64, 22),
      (72, 23), (80, 24)] ∧ readLE out (r 2 - 88#64) 8 = readLE out cell 8) ?_ ?_
  · refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩, ?_⟩ <;> rv_fact
  rintro out ⟨changes, saved, sg⟩
  have same := one_frozen changes stack
  have since := one_since changes taken
  refine reached ⟨⟨(start ()).frozen same, ?_, ?_, saved, sg, since⟩, changes, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rv_fact

/-- The conditions of the request for the new array. -/
theorem CacheRehashSite.arraySite (site : CacheRehashSite p lib H v s n cell r m)
    (setting : CoinSetting p lib H cell mid) (since : Since H [] S 0 m mid)
    (cache : CacheAt p H v s mid) (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = r 2 - 96#64)
    (w10 : w 10 = v + 384#64) (w11 : w 11 = BitVec.ofNat 64 n) :
    ArraySite p lib H s.pool s.cells s.free s.rest s.links s.chunks cell n w mid := by
  have stack := site.stack
  have object := cache.object
  have away := site.off _ (.head _)
  have low : Part (r 2 - 96#64 - 4160#64, 4160) (r 2 - 4256#64, 4256) := by region
  refine ⟨setting, w1, ?_, ?_, ?_, ?_, ?_, w11, by have := site.many; omega, site.few,
    cache.pooled, ?_, since.left (by simpa using site.room)⟩
  · rw [w2]
    region
  · rw [w2]
    exact since.owned (taken_part site.stackTaken low)
  · rw [w10]
    region
  · rw [w10]
    exact cache.pool
  · rw [w2, w10]
    exact (away.mono low).mono_right (by region)
  · rw [w2]
    exact fun f mem => (site.pool_off f mem).mono low

set_option maxRecDepth 65536 in
/-- The function has the new array. -/
theorem rehashStart (site : CacheRehashSite p lib H v s n cell r m)
    (named : ∀ e ∈ s.entries, name e.node = e.key) :
    Leads p lib ⟨coreRV64RehashNodesBase, r, m⟩
      (Reached (coreRV64RehashNodesBase + 76#64) fun u heap =>
        (∃ b, Relinking p lib H cell v s b n name r m [] s.entries u heap) ∧
          u 9 = s.nodes.headD 0#64) := by
  refine (rehashOpen site).bind fun t hold => ?_
  obtain ⟨at_, frame, changes, u10, u11, u18, u20, u23⟩ := hold
  obtain ⟨_, u, mid⟩ := t
  subst at_
  dsimp only at frame changes u10 u11 u18 u20 u23
  have stack := site.stack
  have object := site.cache.object
  have objectOff := site.off _ (.head _)
  have one := one_since changes site.stackTaken
  have cache := site.cache.through (F := []) one.plain (by
    simpa using fun a k mem => site.off (a, k) mem)
  have pool := cache.pool
  have u2 := frame.top
  obtain ⟨-, -, -, guard, guardFixed, keep, -⟩ := id frame.setting.host
  have code' := frame.setting.code .rehashNodes
  rv_run code' 0
  rv_heap (leads_allocateBuckets (site.arraySite frame.setting one cache (by simp [Btcd.RiscV.put])
    (by rv_fact) (by rv_fact) (by rv_fact))) with q heap same keeps grant
  rename_i still top
  obtain ⟨b, q10⟩ : ∃ b, q 10 = b := ⟨_, rfl⟩
  rw [q10] at grant
  obtain ⟨holds, zeros, step⟩ := grant
  replace holds := holds.before one
  have origin : Origin H s m (b, 8 * n) := holds.2.2.1
  have zone := site.cache.zone holds.1 origin (Nat.lt_of_lt_of_le Nat.zero_lt_two site.many)
    site.few site.setting.host.null
  have low : Part (r 2 - 96#64 - 4160#64, 4160) (r 2 - 4256#64, 4256) := by region
  have frame96 : Part (r 2 - 96#64, 96) (r 2 - 4256#64, 4256) := by region
  have front : Part (v + 408#64, 8) (v, 456) := by region
  replace step : Since H [] ((r 2 - 96#64 - 4160#64, 4160) :: poolIdle s.pool s.free s.rest s.links)
      (arrayCost n) mid heap := by
    simpa only [show Btcd.RiscV.put u 1 5390510#64 2 = r 2 - 96#64 by rv_fact] using step
  have second : CacheRehashFrame p lib H cell (workOf v s) (arrayCost n) r q m heap := by
    have := (frame.wider (S' := workOf v s) (Nat.le_refl 0) (by simp)).after (w := q)
      site.stackTaken same step (List.forall_mem_cons.mpr ⟨by region, fun w mem => ?_⟩)
      (List.forall_mem_cons.mpr ⟨.inl ⟨_, .head _, low⟩, fun w mem => .inl
        ⟨w, .tail _ (.tail _ (List.mem_append_left _ mem)), .refl⟩⟩) (by rv_fact) (by rv_keeps)
    · rwa [Nat.zero_add] at this
    · exact (site.work_off w (.tail _ (List.mem_append_left _ mem))).mono_right frame96
  have list (y : Word) (mem : y ∈ s.nodes) : Copy mid heap y y 8 := by
    obtain ⟨e, at_, rfl⟩ := List.mem_map.mp mem
    have node := cache.entries e at_
    have head : Part (e.node, 8) (e.node, 120) := .head (by omega)
    refine step.copy (taken_part node.taken head) (List.forall_mem_cons.mpr ⟨?_, fun w mem => ?_⟩)
    · exact ((site.cache.node_off at_ site.off).mono low).mono_right head
    · exact ((cache.pooled.idle mem).2.1 _ (CacheShape.entry_cell at_)).symm.mono_right head
  have chain : readLE heap (v + 408#64) 8 = s.nodes.headD 0#64 ∧
      ∀ x xs, s.entries = x :: xs → Chained heap x.node (xs.map Entry.node) := by
    obtain ⟨_, row, -⟩ := cache.row
    have words : Copy mid heap (v + 408#64) (v + 408#64) 8 := by
      refine step.copy (taken_part cache.taken front) (List.forall_mem_cons.mpr ⟨?_, fun w mem => ?_⟩)
      · exact (objectOff.mono low).mono_right front
      · exact ((cache.pooled.idle mem).2.2 _ cache.pool_off).symm.mono_right front
    have chain := row.chain.copied words list
    refine ⟨?_, fun x xs eq => ?_⟩
    · cases eq : s.nodes with
      | nil => rw [eq] at chain; exact chain
      | cons y ys => rw [eq] at chain; exact chain.1
    · rw [CacheShape.nodes, eq] at chain
      exact chain.2
  obtain ⟨first, links⟩ := chain
  have code' := second.setting.code .rehashNodes
  clear list step keeps changes
  have own : Span p.writable (v + 408#64) 8 := by region
  rv_run code' 76
  refine leads_pause (known := fun out => Changes [(v + 408#64, 8)] heap out ∧
    readLE out (v + 408#64) 8 = 0#64) ⟨by region, by rv_fact⟩ ?_
  rintro out ⟨changes, none⟩
  have still := changes_frozen (p := p) changes (List.forall_mem_singleton.mpr own)
  have work := site.cache.work_taken _ (.head _)
  have store := one_since changes (second.since.owned work)
  have third := second.after (w := q) site.stackTaken still store (List.forall_mem_singleton.mpr
    ((site.work_off _ (.head _)).mono_right frame96)) (List.forall_mem_singleton.mpr
      (.inl ⟨_, .tail _ (.head _), .refl⟩)) rfl fun _ _ => rfl
  rw [Nat.add_zero] at third
  have holds := holds.through site.cache.pooled store (List.forall_mem_singleton.mpr
    (.inr (.inr ⟨work, fun f mem => (site.cache.pool_off f mem).mono front⟩)))
  have kept := frame.kept
  refine reached ⟨⟨b, ⟨third.setting, by rv_fact, by rv_keeps, third.saved, third.guarded,
    third.since⟩, holds, by simp, .nil none fun i lt => ?_, fun x xs eq => ?_, by simp, ?_, ?_, ?_,
    ?_, ?_, ?_⟩, ?_⟩
  · refine (zone.word_kept changes lt ?_).trans (zeros i lt)
    exact List.forall_mem_singleton.mpr (.inl ⟨_, .head _, rfl⟩)
  · refine (links x xs eq).same fun y mem => ?_
    have inside : y ∈ s.nodes := by rw [CacheShape.nodes, eq]; exact mem
    refine zone.link_kept changes (.tail _ inside) (List.forall_mem_singleton.mpr
      (.inl ⟨_, .head _, fun eq => ?_, rfl⟩))
    exact (List.nodup_cons.mp zone.once).1 (eq ▸ inside)
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
