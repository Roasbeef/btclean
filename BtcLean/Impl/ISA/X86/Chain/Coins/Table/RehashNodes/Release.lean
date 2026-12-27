import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolTake
import BtcLean.Impl.ISA.X86.Chain.Coins.AlignedLibrary
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.RehashNodes.Relinked
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
# The release of the old bucket array of a coin cache on x86-64

The word in the cache object needs no release. A small array goes back to the pool, and a large
one to the allocator.

Checked claims:

* `rehashRelease`: the old array is gone, and the new table is complete.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheShape Entry Since Sparing Through apart_ne arrayCell
  changes_frozen head_word one_since part_slice poolParts shift_three taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {v b fs : Word}
  {s : CacheShape} {n : Nat} {name : Word → OutPoint} {r u : Nat → Word} {m heap : Memory}
  {es : List Entry} {g : Flags}

/-- The old array and its size have not changed. -/
private theorem old_array (site : CacheRehashSite p lib H v s n fs r m)
    (now : Relinking p lib H fs v s b n name r m es [] u heap) :
    readLE heap (v + 392#64) 8 = s.array ∧ readLE heap (v + 400#64) 8 = BitVec.ofNat 64 s.count ∧
      readLE heap (v + 384#64) 8 = s.pool :=
  ⟨(read_copied (now.words site (o := 392) (k := 8) (by omega))).trans site.cache.array,
    (read_copied (now.words site (o := 400) (k := 8) (by omega))).trans site.cache.count,
    (read_copied (now.words site (o := 384) (k := 8) (by omega))).trans site.cache.pool⟩

set_option maxRecDepth 65536 in
/-- The old array was the word in the object. -/
private theorem release_none (site : CacheRehashSite p lib H v s n fs r m)
    (now : Relinking p lib H fs v s b n name r m es [] u heap) (one : s.count = 1)
    (at_ : s.array = v + 440#64) :
    Leads p lib ⟨coreAMD64RehashNodesBase + 162#64, u, g, heap, fs⟩
      (Reached (coreAMD64RehashNodesBase + 227#64) fs
        (Relinked p lib H fs v s b n name r m es)) := by
  have object : Owned (reads p) (writes p) 8 (v, 456) := site.cache.object
  have stack := site.stack
  obtain ⟨array, count, -⟩ := old_array site now
  rw [at_] at array
  have u3 := now.frame.u3
  have u4 := now.frame.u4
  have single := now.frame.single
  have code' := now.frame.setting.code .rehashNodes
  have small : s.small = [] := ite_eq_right (by omega)
  have large : s.large = [] := ite_eq_right (by omega)
  have pool := now.holds.pooled site.cache.pooled
  rw [CacheShape.cells, small, List.nil_append] at pool
  x_run code' 227
  refine reached (now.released site .refl (T := []) (large.symm ▸ .refl) (by simp) pool
    (by x_keeps) (by have := now.frame.df; x_fact))

set_option maxRecDepth 65536 in
/-- The old array was a cell of the pool. -/
private theorem release_small (site : CacheRehashSite p lib H v s n fs r m)
    (now : Relinking p lib H fs v s b n name r m es [] u heap) (more : 1 < s.count)
    (few : s.count ≤ 18) :
    Leads p lib ⟨coreAMD64RehashNodesBase + 162#64, u, g, heap, fs⟩
      (Reached (coreAMD64RehashNodesBase + 227#64) fs
        (Relinked p lib H fs v s b n name r m es)) := by
  have object : Owned (reads p) (writes p) 8 (v, 456) := site.cache.object
  have stack := site.stack
  obtain ⟨array, count, poolWord⟩ := old_array site now
  have u3 := now.frame.u3
  have u4 := now.frame.u4
  have single := now.frame.single
  have code' := now.frame.setting.code .rehashNodes
  have small : s.small = [(s.array, 8 * s.count)] := ite_eq_left ⟨more, few⟩
  have large : s.large = [] := ite_eq_right (by omega)
  have mem : (s.array, 8 * s.count) ∈ s.small := by simp [small]
  have front : Part (v + 440#64, 8) (v, 456) := by region
  have other : s.array ≠ v + 440#64 := (apart_ne ((site.cache.cell_off (CacheShape.cell_mem
    (List.mem_append_left _ mem))).mono front) (by omega) (by omega)).symm
  x_run code' 227
  rw [ite_eq_right other]
  x_run code' 227 312
  have bytes : (BitVec.ofNat 64 (8 * s.count)).toNat = 8 * s.count := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [shift_three, ite_eq_right (show ¬144 < (BitVec.ofNat 64 (8 * s.count)).toNat by omega)]
  obtain ⟨⟨free', rest', links', chunks', pool, spread, far⟩, block⟩ :=
    now.holds.pooled site.cache.pooled
  rw [CacheShape.cells, small] at pool
  x_run code' 214
  obtain ⟨z, eq⟩ : ∃ z, s.pool + BitVec.ofNat 64 (8 * s.count) = z := ⟨_, rfl⟩
  have head := head_word eq
  have near : Part (z + 32#64, 8) (s.pool, 200) := by
    rw [head]
    exact part_slice (by omega)
  have own : Owned (reads p) (writes p) 8 (s.array, 8 * s.count) := site.cache.owned
  have first : Part (s.array, 8) (s.array, 8 * s.count) := .head (by omega)
  have apart : Apart (s.array, 8) (z + 32#64, 8) := by
    refine ((site.cache.pooled.beside (CacheShape.cell_mem (List.mem_append_left _ mem)) _
      (.head _)).mono near).symm.mono first
  have slot : Owned (reads p) (writes p) 8 (z + 32#64, 8) := by
    rw [head]
    exact pool.head_owned (by omega)
  have place : Owned (reads p) (writes p) 8 (s.array, 8) :=
    ⟨⟨own.aligned, by simpa using own.read.field 0 8 (by omega)⟩,
      by simpa using own.write.field 0 8 (by omega)⟩
  have index : (BitVec.ofNat 64 (8 * s.count) >>> 3 +
      if (BitVec.ofNat 64 (8 * s.count)).toNat < 1 then 1#64 else 0#64) =
      BitVec.ofNat 64 s.count := by
    rw [ite_eq_right (by omega), BitVec.add_zero]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.shiftRight_eq_div_pow]
    omega
  have addr : s.pool + (BitVec.ofNat 64 s.count <<< 3 + 32#64) = z + 32#64 := by
    rw [shift_three, ← BitVec.add_assoc, eq]
  have slot' : Owned (reads p) (writes p) 8 (s.pool + (BitVec.ofNat 64 s.count <<< 3 + 32#64), 8) :=
    addr.symm ▸ slot
  rw [index]
  x_run code' 227
  rw [addr]
  refine leads_pause (known := fun out => Changes [(s.array, 8), (z + 32#64, 8)] heap out ∧
    readLE out s.array 8 = readLE heap (z + 32#64) 8 ∧ readLE out (z + 32#64) 8 = s.array)
    ⟨by region, by x_fact, by x_fact⟩ ?_
  rintro out ⟨changes, link, top⟩
  have still : Frozen (user p) heap out := changes_frozen (p := user p) changes
    (by simpa using ⟨place.write, slot.write⟩)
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
  refine reached (now.released site still step'
    (List.forall_mem_cons.mpr ⟨.inr (.inl ⟨_, mem, first⟩),
      List.forall_mem_singleton.mpr (.inr (.inr near))⟩)
    ⟨⟨_, _, _, _, next, spread, far⟩, fun many => ⟨?_, (block many).2⟩⟩ (by x_keeps)
    (by have := now.frame.df; x_fact))
  exact step.blocks _ _ (by omega) (block many).2.1 (block many).1 (by simp)

set_option maxRecDepth 65536 in
/-- The old array was a block of its own. -/
private theorem release_large (site : CacheRehashSite p lib H v s n fs r m)
    (now : Relinking p lib H fs v s b n name r m es [] u heap) (more : 18 < s.count)
    (live : H.block m s.array (8 * s.count)) (nonzero : s.array ≠ 0#64) :
    Leads p lib ⟨coreAMD64RehashNodesBase + 162#64, u, g, heap, fs⟩
      (Reached (coreAMD64RehashNodesBase + 227#64) fs
        (Relinked p lib H fs v s b n name r m es)) := by
  have object : Owned (reads p) (writes p) 8 (v, 456) := site.cache.object
  have stack := site.stack
  have bound := site.cache.few
  obtain ⟨array, count, poolWord⟩ := old_array site now
  have u3 := now.frame.u3
  have u4 := now.frame.u4
  have single := now.frame.single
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
  have keep := now.frame.setting.host.keep
  have df := now.frame.df
  have start := fun _ : Unit => now
  have code' := now.frame.setting.code .rehashNodes
  clear now
  have bytes : (BitVec.ofNat 64 (8 * s.count)).toNat = 8 * s.count := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  x_run code' 227
  rw [ite_eq_right other]
  x_run code' 227 312
  rw [shift_three, ite_eq_left (show 144 < (BitVec.ofNat 64 (8 * s.count)).toNat by omega)]
  x_run code' 227
  have low : Part (r 4 - 4200#64, 4112) (r 4 - 4248#64, 4256) := by region
  have push : Changes [(r 4 - 96#64, 8)] heap
      (storeLE 8 heap (r 4 + 18446744073709551520#64) 6957410#64) := by region
  have pushStill : Frozen (user p) heap
      (storeLE 8 heap (r 4 + 18446744073709551520#64) 6957410#64) :=
    changes_frozen (p := user p) push (by simpa using by region)
  have pushed := one_since (H := H) push ((start ()).frame.since.owned
    (taken_part site.stackTaken (show Part (r 4 - 96#64, 8) (r 4 - 4248#64, 4256) by region)))
  have block := pushed.blocks _ _ (by omega) nonzero there (by simp)
  have ret : readLE (storeLE 8 heap (r 4 + 18446744073709551520#64) 6957410#64)
      (r 4 - 96#64) 8 = 6957410#64 := by x_fact
  refine leads_handed (leads_deleteAligned (n := 8 * s.count) aligned ?link ?df ?stack ?top ?align
    ?block) keep fun q g1 out top1 kept1 forward keeps release still => ?back
  case link => x_side
  case df => x_fact
  case stack => simp only [↓readPut]; region
  case top => simp only [↓readPut]; region
  case align => simp only [↓readPut]
  case block => simpa only [↓readPut] using block
  simp only [↓readPut] at top1 kept1 release
  have q4 : q 4 = r 4 - 88#64 := by rw [top1]; bv_omega
  rw [show r 4 + 18446744073709551520#64 - 4096#64 = r 4 - 4192#64 by bv_omega] at release
  replace now := start ()
  have setting := now.frame.setting.frozen (pushStill.trans still)
  have code' := setting.code .rehashNodes
  have kept : RV64.Wide.Keeps [3, 4, 5, 12] q u := fun i mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact (kept1 3 (by decide)).trans (by simp only [↓readPut]; exact u3.symm)
    · exact q4.trans u4.symm
    · exact (kept1 5 (by decide)).trans (by simp only [↓readPut])
    · exact (kept1 12 (by decide)).trans (by simp only [↓readPut])
  have before := pushed.parts (T := [(r 4 - 4200#64, 4112)])
    (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
  have step := before.before (Since.release release)
    (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
  rw [← large, Nat.add_zero] at step
  have through : Through H H.room [(s.array, 8 * s.count)] [(r 4 - 4200#64, 4112)] 0 heap out := by
    rw [← large]
    exact step.through (fun g mem => ⟨g, mem, .refl⟩) (fun g mem => by
      rw [large, List.mem_singleton] at mem
      subst mem
      dsimp only
      omega) step.room
  have mine : H.Owned m s.array (8 * s.count) := H.inside _ _ _ live
  have outer : ∀ f ∈ poolParts s.pool s.links s.chunks, Apart f (s.array, 8 * s.count) :=
    fun f at_ => (site.cache.large_off mem f (.tail _ (List.mem_append_left _ at_))).symm
  obtain ⟨⟨free', rest', links', chunks', pool, spread, far⟩, grows⟩ := pool
  have next := pool.through through (List.forall_mem_singleton.mpr fun f at_ =>
    (spread.apart mine outer f at_).symm) (List.forall_mem_singleton.mpr (.inr fun f at_ =>
      ((spread.apart site.stackTaken (fun g inside => (site.pool_off g inside).symm) f
        at_).symm).mono low))
  have still' := pushStill.trans still
  rw [show readLE (storeLE 8 heap (r 4 + 18446744073709551520#64) 6957410#64) (_ : Word) 8 =
      6957410#64 by
    simp only [↓readPut]
    rw [show r 4 + 18446744073709551520#64 = r 4 - 96#64 by bv_omega] at ret ⊢
    exact ret]
  x_run code' 227
  refine reached (now.released (w := q) site still' step
    (List.forall_mem_singleton.mpr (.inl .refl))
    ⟨⟨_, _, _, _, next, spread, far⟩, fun many => ⟨?_, (grows many).2⟩⟩ kept forward)
  exact step.blocks _ _ (by omega) (grows many).2.1 (grows many).1 (by
    rw [large]
    exact List.forall_mem_singleton.mpr
      (apart_ne ((grows many).2.2.apart mine) (by omega) (by omega)))

/-- The function gives the old array back. -/
theorem rehashRelease (site : CacheRehashSite p lib H v s n fs r m)
    (now : Relinking p lib H fs v s b n name r m es [] u heap) :
    Leads p lib ⟨coreAMD64RehashNodesBase + 162#64, u, g, heap, fs⟩
      (Reached (coreAMD64RehashNodesBase + 227#64) fs
        (Relinked p lib H fs v s b n name r m es)) := by
  rcases site.cache.held with ⟨one, at_⟩ | ⟨more, few⟩ | ⟨many, live, nonzero⟩
  · exact release_none site now one at_
  · exact release_small site now more few
  · exact release_large site now many live nonzero

end BtcLean.Impl.ISA.X86.Chain
