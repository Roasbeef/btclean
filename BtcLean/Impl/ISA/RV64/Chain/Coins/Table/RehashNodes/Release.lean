import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolTake
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.RehashNodes.Relinked

/-!
# The release of the old bucket array of a coin cache on RV64

The word in the cache object needs no release. A small array goes back to the pool, and a large
one to the allocator.

Checked claims:

* `rehashRelease`: the old array is gone, and the new table is complete.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {v b cell : Word}
  {s : CacheShape} {n : Nat} {name : Word → OutPoint} {r u w : Nat → Word} {m heap out : Memory}
  {es : List Entry}

/-- The old array and its size have not changed. -/
private theorem old_array (site : CacheRehashSite p lib H v s n cell r m)
    (now : Relinking p lib H cell v s b n name r m es [] u heap) :
    readLE heap (v + 392#64) 8 = s.array ∧ readLE heap (v + 400#64) 8 = BitVec.ofNat 64 s.count ∧
      readLE heap (v + 384#64) 8 = s.pool :=
  ⟨(read_copied (now.words site (o := 392) (k := 8) (by omega))).trans site.cache.array,
    (read_copied (now.words site (o := 400) (k := 8) (by omega))).trans site.cache.count,
    (read_copied (now.words site (o := 384) (k := 8) (by omega))).trans site.cache.pool⟩

set_option maxRecDepth 65536 in
/-- The old array was the word in the object. -/
private theorem release_none (site : CacheRehashSite p lib H v s n cell r m)
    (now : Relinking p lib H cell v s b n name r m es [] u heap) (one : s.count = 1)
    (at_ : s.array = v + 440#64) :
    Leads p lib ⟨coreRV64RehashNodesBase + 128#64, u, heap⟩
      (Reached (coreRV64RehashNodesBase + 174#64) (Relinked p lib H cell v s b n name r m es)) := by
  have object := site.cache.object
  obtain ⟨array, count, -⟩ := old_array site now
  rw [at_] at array
  have u18 := now.u18
  have u24 := now.u24
  have code' := now.frame.setting.code .rehashNodes
  have small : s.small = [] := ite_eq_right (by omega)
  have large : s.large = [] := ite_eq_right (by omega)
  have pool := now.holds.pooled site.cache.pooled
  rw [CacheShape.cells, small, List.nil_append] at pool
  rv_run code' 174
  refine reached (now.released site .refl (T := []) (large.symm ▸ .refl) (by simp) pool
    (by rv_fact) ?_)
  rv_keeps

set_option maxRecDepth 65536 in
/-- The old array was a cell of the pool. -/
private theorem release_small (site : CacheRehashSite p lib H v s n cell r m)
    (now : Relinking p lib H cell v s b n name r m es [] u heap) (more : 1 < s.count)
    (few : s.count ≤ 18) :
    Leads p lib ⟨coreRV64RehashNodesBase + 128#64, u, heap⟩
      (Reached (coreRV64RehashNodesBase + 174#64) (Relinked p lib H cell v s b n name r m es)) := by
  have object := site.cache.object
  obtain ⟨array, count, poolWord⟩ := old_array site now
  have u18 := now.u18
  have u24 := now.u24
  have code' := now.frame.setting.code .rehashNodes
  have small : s.small = [(s.array, 8 * s.count)] := ite_eq_left ⟨more, few⟩
  have large : s.large = [] := ite_eq_right (by omega)
  have mem : (s.array, 8 * s.count) ∈ s.small := by simp [small]
  have front : Part (v + 440#64, 8) (v, 456) := by region
  have other : s.array ≠ v + 440#64 := (apart_ne ((site.cache.pooled.off (CacheShape.cell_mem
    (List.mem_append_left _ mem)) site.cache.pool_off).mono front) (by omega) (by omega)).symm
  obtain ⟨⟨free', rest', links', chunks', pool, spread, far⟩, block⟩ :=
    now.holds.pooled site.cache.pooled
  rw [CacheShape.cells, small] at pool
  rv_run code' 174 140
  refine leads_branch (fun eq => absurd eq other) fun _ => ?_
  rv_run code' 142
  rw [shift_three]
  rv_run code' 248 154
  rw [toNat_small (by omega)]
  refine leads_branch (fun many => by omega) fun _ => ?_
  rv_run code' 166
  have size : ((if (BitVec.ofNat 64 (8 * s.count)).toNat < 1 then 1#64 else 0#64) +
      BitVec.ofNat 64 (8 * s.count) >>> 3) <<< 3 = BitVec.ofNat 64 (8 * s.count) := by
    rw [BitVec.add_comm]
    exact size_round (by omega) (by omega)
  rw [size]
  obtain ⟨z, eq⟩ : ∃ z, s.pool + BitVec.ofNat 64 (8 * s.count) = z := ⟨_, rfl⟩
  have head := head_word eq
  have near : Part (z + 32#64, 8) (s.pool, 200) := by
    rw [head]
    exact part_slice (by omega)
  have own := site.cache.owned
  have first : Part (s.array, 8) (s.array, 8 * s.count) := .head (by omega)
  have apart : Apart (s.array, 8) (z + 32#64, 8) := by
    refine ((site.cache.pooled.beside (CacheShape.cell_mem (List.mem_append_left _ mem)) _
      (.head _)).mono near).symm.mono first
  have slot : Owned p.readable p.writable 8 (z + 32#64, 8) := by
    rw [head]
    exact pool.head_owned (by omega)
  have place : Owned p.readable p.writable 8 (s.array, 8) :=
    ⟨⟨own.aligned, by simpa using own.read.field 0 8 (by omega)⟩,
      by simpa using own.write.field 0 8 (by omega)⟩
  rv_run code' 168
  rw [eq]
  rv_run code' 174
  refine leads_pause (known := fun out => Changes [(s.array, 8), (z + 32#64, 8)] heap out ∧
    readLE out s.array 8 = readLE heap (z + 32#64) 8 ∧ readLE out (z + 32#64) 8 = s.array) ?_ ?_
  · refine ⟨?_, ?_, ?_⟩ <;> rv_fact
  rintro out ⟨changes, link, top⟩
  have still : Frozen p heap out := changes_frozen changes (by simpa using ⟨place.write,
    slot.write⟩)
  replace pool := pool.perm (cells' := (s.array, 8 * s.count) :: (arrayCell n b ++
    (s.entries.map Entry.range ++ s.extra))) List.perm_middle.symm
  have cell := (pool.cell (c := (s.array, 8 * s.count)) (.tail _ (List.mem_append_right _
    (.head _)))).2
  have step : Since H [] [(s.array, 8), (z + 32#64, 8)] 0 heap out := .changes changes (by
    simpa using ⟨taken_part cell first, taken_part pool.taken near⟩)
  have next := pool.push (by omega) (by omega) step (by
    simp only [Sparing, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨.inl ⟨_, .tail _ (.head _), first⟩, .inl ⟨_, .head _, by rw [head]; exact .refl⟩⟩)
    (by rw [← head]; exact link) (by rw [← head]; exact top)
  have step' : Since H s.large [(s.array, 8), (z + 32#64, 8)] 0 heap out := by
    rw [large]
    exact step
  refine reached (now.released site still step' ?_ ⟨⟨_, _, _, _, next, spread, far⟩,
    fun many => ⟨?_, (block many).2⟩⟩ (by rv_fact) ?_)
  · refine List.forall_mem_cons.mpr ⟨.inr (.inl ⟨_, mem, first⟩), ?_⟩
    exact List.forall_mem_singleton.mpr (.inr (.inr near))
  · exact step.blocks _ _ (by omega) (block many).2.1 (block many).1 (by simp)
  · rv_keeps

set_option maxRecDepth 65536 in
/-- The old array was a block of its own. -/
private theorem release_large (site : CacheRehashSite p lib H v s n cell r m)
    (now : Relinking p lib H cell v s b n name r m es [] u heap) (more : 18 < s.count)
    (live : H.block m s.array (8 * s.count)) (nonzero : s.array ≠ 0#64) :
    Leads p lib ⟨coreRV64RehashNodesBase + 128#64, u, heap⟩
      (Reached (coreRV64RehashNodesBase + 174#64) (Relinked p lib H cell v s b n name r m es)) := by
  have object := site.cache.object
  have stack := site.stack
  have bound := site.cache.few
  obtain ⟨array, count, poolWord⟩ := old_array site now
  have u18 := now.u18
  have u2 := now.frame.top
  have u24 := now.u24
  have small : s.small = [] := ite_eq_right (by omega)
  have large : s.large = [(s.array, 8 * s.count)] := ite_eq_left more
  have mem : (s.array, 8 * s.count) ∈ s.large := by simp [large]
  have front : Part (v + 440#64, 8) (v, 456) := by region
  have away := site.cache.object_off _ (List.mem_append_right _ (List.mem_append_left _ mem))
  have other : s.array ≠ v + 440#64 := (apart_ne (away.mono front) (by omega) (by omega)).symm
  have pool := now.holds.pooled site.cache.pooled
  rw [CacheShape.cells, small, List.nil_append] at pool
  have there := now.frame.since.blocks _ _ (by omega) nonzero live (by simp)
  have aligned := now.frame.setting.aligned
  have start := fun _ : Unit => now
  obtain ⟨-, -, -, guard, guardFixed, keep, -⟩ := id now.frame.setting.host
  have code' := now.frame.setting.code .rehashNodes
  clear now
  rv_run code' 174 140
  refine leads_branch (fun eq => absurd eq other) fun _ => ?_
  rv_run code' 142
  rw [shift_three]
  rv_run code' 248 154
  rw [toNat_small (by omega)]
  refine leads_branch (fun _ => ?_) fun few => by omega
  rv_run code'
  rv_heap (leads_deleteAligned (n := 8 * s.count) aligned) with q out same keeps release
  rename_i saves top
  rv_run code' 174
  have eq : r 2 - 96#64 - 4096#64 = r 2 - 4192#64 := by rw [BitVec.sub_sub]; rfl
  have low : Part (r 2 - 4192#64, 4096) (r 2 - 4256#64, 4256) := by region
  rw [eq] at release
  have step := Since.release release
  have through : Through H H.room [(s.array, 8 * s.count)] [(r 2 - 4192#64, 4096)] 0 heap out :=
    step.through (fun g mem => ⟨g, mem, .refl⟩) (List.forall_mem_singleton.mpr (by
      dsimp only
      omega)) step.room
  have mine : H.Owned m s.array (8 * s.count) := H.inside _ _ _ live
  have outer : ∀ f ∈ poolParts s.pool s.links s.chunks, Apart f (s.array, 8 * s.count) := by
    have apart := (List.pairwise_append.mp (List.pairwise_cons.mp site.cache.apart).2).2.2
    exact fun f at_ => apart f at_ _ (List.mem_append_left _ mem)
  obtain ⟨⟨free', rest', links', chunks', pool, spread, far⟩, block⟩ := pool
  have next := pool.through through (List.forall_mem_singleton.mpr fun f at_ =>
    (spread.apart mine outer f at_).symm) (List.forall_mem_singleton.mpr (.inr fun f at_ =>
      ((spread.apart site.stackTaken (fun g inside => (site.pool_off g inside).symm) f
        at_).symm).mono low))
  refine reached ((start ()).released (w := q) site same (T := [(r 2 - 4192#64, 4096)])
    (large.symm ▸ step) (List.forall_mem_singleton.mpr (.inl rfl))
    ⟨⟨_, _, _, _, next, spread, far⟩, fun many =>
      ⟨?_, (block many).2⟩⟩ (by rv_fact) (by rv_keeps))
  exact step.blocks _ _ (by omega) (block many).2.1 (block many).1 (List.forall_mem_singleton.mpr
    (apart_ne ((block many).2.2.apart mine) (by omega) (by omega)))

/-- The function gives the old array back. -/
theorem rehashRelease (site : CacheRehashSite p lib H v s n cell r m)
    (now : Relinking p lib H cell v s b n name r m es [] u heap) :
    Leads p lib ⟨coreRV64RehashNodesBase + 128#64, u, heap⟩
      (Reached (coreRV64RehashNodesBase + 174#64) (Relinked p lib H cell v s b n name r m es)) := by
  rcases site.cache.held with ⟨one, at_⟩ | ⟨more, few⟩ | ⟨many, live, nonzero⟩
  · exact release_none site now one at_
  · exact release_small site now more few
  · exact release_large site now many live nonzero

end BtcLean.Impl.ISA.RV64.Chain
