import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FindNode
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.InsertNode.Open
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.RehashNodes
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
# The table of a coin cache before it gets a new entry on x86-64

Checked claims:

* `insertGrow`: the table is large enough for a new entry. The function has the bucket of the entry.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheEntryAt CacheShape Entry Since Spread Through
  arrayCost changes_copy changes_frozen copy_trans entryLimit outPointHash part_slice poolParts
  rehashWork reserve reserve_grows room_fewer table_slice taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The function is ready to link the entry `e` into the table with the parts `z`. The table had
the parts `s` at the start. -/
structure InsertReady (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs v : Word)
    (s : CacheShape) (e : Entry) (r : Nat → Word) (m : Memory) (z : CacheShape) (c : Nat)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  frame : InsertFrame p lib H fs v e r u m heap
  /-- The cache. -/
  cache : CacheAt (user p) H v z heap
  /-- Its keys, its pool, its ring and its entries are the same. -/
  same : z.k0 = s.k0 ∧ z.k1 = s.k1 ∧ z.pool = s.pool ∧ z.ring = s.ring ∧ z.extra = s.extra
  /-- The order of the entries may differ. -/
  order : z.entries.Perm s.entries
  /-- The new entry. -/
  entry : CacheEntryAt (user p) H e heap
  /-- What has changed. -/
  step : Through H H.room (s.ranges v) [(r 4 - 4352#64, 4352)] c m heap
  /-- The cost comes out of the reserve. -/
  cost : c + reserve z.count ≤ reserve s.count
  /-- The ranges of the cache. -/
  spread : Spread H m (s.ranges v) (z.ranges v)
  /-- The other words of the object. -/
  low : Copy m heap v v 56
  /-- The bucket. -/
  u5 : u 5 = BitVec.ofNat 64 (z.bucketOf e.key)

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {v fs : Word} {s : CacheShape}
  {e : Entry} {r u : Nat → Word} {m heap out : Memory} {c : Nat} {g : Flags}

/-- What the function knows after the answer of the growth policy. -/
private theorem insert_asked (site : InsertNodeSite p lib H v s e fs r m)
    (changes : Changes [(r 4 - 4352#64, 4352), (v + 432#64, 8)] m heap) :
    CacheAt (user p) H v s heap ∧ CacheEntryAt (user p) H e heap ∧
      Through H H.room (s.ranges v) [(r 4 - 4352#64, 4352)] 0 m heap ∧ Copy m heap v v 56 := by
  have policy : Part (v + 432#64, 8) (v, 456) := by region
  have under : Part (r 4 - 4352#64, 4352) (r 4 - 4360#64, 4368) := by region
  have pool := site.cache.pool_off
  have step : Since H [] [(r 4 - 4352#64, 4352), (v + 432#64, 8)] 0 m heap :=
    .changes changes (List.forall_mem_cons.mpr ⟨taken_part site.stackTaken under,
      List.forall_mem_singleton.mpr (taken_part site.cache.taken policy)⟩)
  have off (f : Word × Nat) (mem : f ∈ s.ranges v) : Apart (r 4 - 4352#64, 4352) f :=
    (site.off f mem).mono under
  refine ⟨site.cache.beside (F := []) step.plain (by simp) ?_, site.entry.lone site.blank
    (F := []) step.plain (by simp) ?_, ?_, ?_⟩
  · exact List.forall_mem_cons.mpr ⟨.inr off, List.forall_mem_singleton.mpr (.inl .refl)⟩
  · refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_singleton.mpr ?_⟩
    · exact ((site.lone_off site.pool_off).mono under).mono_right (by region)
    · exact ((site.lone_off pool).mono (table_slice (o := 432) (by omega))).mono_right (by region)
  · refine step.plain.view (F := []) (by simp) (List.forall_mem_cons.mpr
      ⟨⟨_, List.mem_append_right _ (.head _), .refl⟩, List.forall_mem_singleton.mpr
        ⟨_, List.mem_append_left _ (.head _), policy⟩⟩)
  · have low : Part (v, 56) (v, 456) := .head (by omega)
    refine step.copy (taken_part site.cache.taken low) (List.forall_mem_cons.mpr
      ⟨(off _ (.head _)).mono_right low, List.forall_mem_singleton.mpr (by region)⟩)

/-- The table before it grows. -/
theorem InsertNodeSite.rehashSite {w : Nat → Word} {mem : Memory} {n : Nat}
    (site : InsertNodeSite p lib H v s e fs r m) (setting : CoinSetting p lib H fs mem)
    (cache : CacheAt (user p) H v s mem)
    (step : Through H H.room (s.ranges v) [(r 4 - 4352#64, 4352)] 0 m mem)
    (link : Canonical (readLE mem (w 4) 8)) (df : Forward w) (w4 : w 4 = r 4 - 64#64)
    (w7 : w 7 = v + 368#64) (w6 : w 6 = BitVec.ofNat 64 n) (two : 2 ≤ n)
    (few : n ≤ 4 * s.entries.length + 32) (double : 2 * s.count ≤ n) :
    CacheRehashSite p lib H v s n fs w mem := by
  have stack := site.stack
  have less : s.entries.length < 8388600 := site.less
  have low : Part (r 4 - 64#64 - 4248#64, 4256) (r 4 - 4360#64, 4368) := by region
  have under : Part (r 4 - 64#64 - 4248#64, 4248) (r 4 - 4352#64, 4352) := by region
  have most : n ≤ 2 ^ 25 := by omega
  have cost := reserve_grows cache.some double most
  refine ⟨setting, link, df, ?_, ?_, ?_, cache, ?_, w7, w6, two, most, ?_⟩
  · rw [w4]
    region
  · rw [w4]
    region
  · rw [w4]
    exact step.owned (taken_part site.stackTaken low) fun f mem =>
      (site.off f mem).symm.mono_right low
  · rw [w4]
    exact fun f mem => (site.off f mem).mono low
  · obtain ⟨k, room⟩ := site.room
    exact ⟨k, step.room _ (room_fewer (n := reserve s.count - arrayCost n) (by
      rwa [Nat.add_zero, Nat.add_assoc, Nat.add_sub_cancel' (by omega)]))⟩

/-- What the function knows after the table has grown. -/
private theorem insert_rehashed {w : Nat → Word} {mid : Memory} {n : Nat}
    (site : InsertNodeSite p lib H v s e fs r m) (rs : CacheRehashSite p lib H v s n fs w mid)
    (w4 : w 4 = r 4 - 64#64) (entry : CacheEntryAt (user p) H e mid)
    (step : Through H H.room (s.ranges v) [(r 4 - 4352#64, 4352)] 0 m mid)
    (low : Copy m mid v v 56)
    (since : Since H s.large ((w 4 - 4248#64, 4248) :: rehashWork v s) (arrayCost n) mid out) :
    CacheEntryAt (user p) H e out ∧ Copy m out v v 56 ∧
      Through H H.room (s.ranges v) [(r 4 - 4352#64, 4352)] (arrayCost n) m out ∧
      Copy mid out (r 4 - 48#64) (r 4 - 48#64) 56 := by
  have stack := site.stack
  have eq : r 4 - 64#64 - 4248#64 = r 4 - 4312#64 := by bv_omega
  have under : Part (r 4 - 4312#64, 4248) (r 4 - 4352#64, 4352) := by region
  have frame : Part (r 4 - 48#64, 56) (r 4 - 4360#64, 4368) := by region
  have range := fun q => rs.range (q := q)
  have cache := rs.cache
  rw [w4, eq] at since range
  have large (g : Word × Nat) (mem : g ∈ s.large) : g ∈ s.ranges v :=
    .tail _ (List.mem_append_right _ (List.mem_append_left _ mem))
  have some (g : Word × Nat) (mem : g ∈ s.large) : 0 < g.2 := by
    unfold CacheShape.large at mem
    split at mem
    · rw [List.mem_singleton.mp mem]
      dsimp only
      omega
    · simp at mem
  have thin := since.through (F := s.large) (fun g mem => ⟨g, mem, .refl⟩) some since.room
  have wide : Through H H.room (s.ranges v) [(r 4 - 4312#64, 4248)] (arrayCost n) mid out :=
    thin.view (fun g mem => ⟨g, large g mem, .refl⟩) (List.forall_mem_cons.mpr
      ⟨⟨_, List.mem_append_right _ (.head _), .refl⟩, fun q mem => by
        obtain ⟨f, inside, part⟩ := cache.rehash_inside q mem
        exact ⟨f, List.mem_append_left _ inside, part⟩⟩)
  have object : Part (v, 56) (v, 456) := .head (by omega)
  have own : e.range ∈ s.small ++ s.extra := site.lone
  have extra : e.range ∈ s.extra := site.extra ▸ .head _
  refine ⟨entry.lone site.blank thin (fun f mem => cache.rehash_extra extra f
    (List.mem_append_left _ mem)) fun q mem => ?_, ?_, ?_, ?_⟩
  · suffices gap : Apart q e.range from
      gap.mono_right (part_slice (a := e.node) (n := 120) (o := 8) (k := 112) (by omega))
    rcases List.mem_append.mp mem with mem | mem
    · exact cache.rehash_extra extra q (List.mem_append_left _ mem)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (site.lone_off site.pool_off).mono (show Part (r 4 - 4312#64, 4248)
        (r 4 - 4360#64, 4368) by region)
    · exact cache.rehash_extra extra q (List.mem_append_right _ mem)
  · exact copy_trans (thin.copy (taken_part cache.taken object) fun q mem =>
      cache.kept_object (range q mem) (.inl .refl)) low
  · have both := step.join wide .refl (List.forall_mem_singleton.mpr
      (.inl ⟨_, List.mem_append_right _ (.head _), under⟩))
    rwa [Nat.zero_add] at both
  · refine wide.copy (step.owned (taken_part site.stackTaken frame) fun f mem =>
      (site.off f mem).symm.mono_right frame) fun q mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · exact (site.off q mem).symm.mono_right frame
    · rw [List.mem_singleton.mp mem]
      region

set_option maxRecDepth 65536 in
/-- The function has asked the growth policy, and the table is large enough for the new entry. -/
theorem insertGrow (site : InsertNodeSite p lib H v s e fs r m) :
    Leads p lib ⟨coreAMD64InsertNodeBase, r, g, m, fs⟩
      (Reached (coreAMD64InsertNodeBase + 74#64) fs fun u heap =>
        ∃ z c, InsertReady p lib H fs v s e r m z c u heap) := by
  refine (insertOpen site).bind fun t hold => ?_
  obtain ⟨at_, fsb, frame, changes, answer, u5, u13⟩ := hold
  obtain ⟨_, u, flags, heap, fsb'⟩ := t
  change fsb' = fs at fsb
  subst at_ fsb'
  dsimp only at frame changes answer u5 u13 site ⊢
  have stack := site.stack
  obtain ⟨cache, entry, step, low⟩ := insert_asked site changes
  have setting := frame.setting
  have keep := setting.host.keep
  have guard := setting.host.guard
  have guardFixed := setting.host.guardFixed
  have code' := setting.code .insertNode
  rcases answer with no | ⟨yes, n, two, few, u2, double⟩
  · x_run code' 74
    rw [ite_eq_left no]
    exact reached ⟨s, 0, frame, cache, ⟨rfl, rfl, rfl, rfl, rfl⟩, .rfl, entry, step, by omega,
      .refl, low, u5⟩
  · x_run code' 152
    rw [ite_eq_right yes]
    have u3 := frame.u3
    have u4 := frame.u4
    have df := frame.df
    x_run code'
    have push : Changes [(r 4 - 64#64, 8)] heap
        (storeLE 8 heap (r 4 + 18446744073709551552#64) 6957654#64) := by region
    have ret : readLE (storeLE 8 heap (r 4 + 18446744073709551552#64) 6957654#64)
        (r 4 + 18446744073709551552#64) 8 = 6957654#64 := by x_fact
    generalize storeLE 8 heap (r 4 + 18446744073709551552#64) 6957654#64 = mid
      at push ret setting code' ⊢
    have pushed : Frozen (user p) heap mid := changes_frozen (p := user p) push
      (by simpa using by region)
    have all : Changes [(r 4 - 4352#64, 4352), (v + 432#64, 8)] m mid :=
      changes.trans (push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩))
    have frame' : InsertFrame p lib H fs v e r u m mid :=
      frame.copied pushed (changes_copy push (List.forall_mem_singleton.mpr (by region)))
        (fun _ _ => rfl) df
    obtain ⟨cache', entry', step', low'⟩ := insert_asked site all
    have rs := site.rehashSite (n := n) (w := put (put (put (put u 7 (v + 368#64)) 6
        (BitVec.ofNat 64 n)) 4 (r 4 + 18446744073709551552#64)) 2
        (r 4 + 18446744073709551560#64)) setting cache' step'
      (by simp only [↓readPut]; rw [ret]; x_side) (by x_fact)
      (by simp only [↓readPut]; bv_omega) (by simp only [↓readPut]) (by simp only [↓readPut])
      two few double
    refine leads_handed (leads_rehashNodes rs) keep
      fun q g1 out top1 kept1 forward _ answer still => ?_
    have w4 : put (put (put (put u 7 (v + 368#64)) 6 (BitVec.ofNat 64 n)) 4
        (r 4 + 18446744073709551552#64)) 2 (r 4 + 18446744073709551560#64) 4 = r 4 - 64#64 := by
      simp only [↓readPut]; bv_omega
    simp only [↓readPut]
    rw [ret]
    obtain ⟨⟨b, es, free, rest, links, chunks, order, cache'', spread⟩, since⟩ := answer
    obtain ⟨entry'', low'', step'', copy⟩ := insert_rehashed site rs w4 entry' step' low' since
    have keptQ : RV64.Wide.Keeps [3, 4, 12, 15] q u := by
      intro i mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · exact (kept1 3 (by decide)).trans (by simp only [↓readPut]; exact u3.symm)
      · rw [top1, w4, u4]; bv_omega
      · exact (kept1 12 (by decide)).trans (by simp only [↓readPut])
      · exact (kept1 15 (by decide)).trans (by simp only [↓readPut])
    have frame'' := frame'.copied still copy keptQ forward
    have q13 : q 13 = outPointHash s.k0 s.k1 e.key :=
      (kept1 13 (by decide)).trans (by simp only [↓readPut])
    clear kept1 top1 frame' frame since low low' copy
    generalize hz : s.rehashed n b es free rest links chunks = z at *
    have parts : z.k0 = s.k0 ∧ z.k1 = s.k1 ∧ z.pool = s.pool ∧ z.ring = s.ring ∧
        z.extra = s.extra ∧ z.count = n ∧ z.entries = es := by
      subst hz
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨k0, k1, pool, ring, extra, count, list⟩ := parts
    have object : Owned (reads p) (writes p) 8 (v, 456) := cache''.object
    have number : readLE out (v + 400#64) 8 = BitVec.ofNat 64 n := count ▸ cache''.count
    have nonzero : ¬BitVec.ofNat 64 n = 0#64 := fun zero => by
      have := congrArg BitVec.toNat zero
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by
        have := site.less; simp only [entryLimit] at this; omega)] at this
      exact absurd this (by simp; omega)
    have rem : outPointHash s.k0 s.k1 e.key % BitVec.ofNat 64 n =
        BitVec.ofNat 64 (z.bucketOf e.key) := by
      have bound : n ≤ 2 ^ 25 := by
        have := site.less; simp only [entryLimit] at this; omega
      apply BitVec.eq_of_toNat_eq
      rw [CacheShape.bucketOf, k0, k1, count, BitVec.toNat_umod, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show (outPointHash s.k0 s.k1 e.key).toNat % n < 2 ^ 64 by
          have := Nat.mod_lt (outPointHash s.k0 s.k1 e.key).toNat (show 0 < n by omega)
          omega)]
    have code'' := frame''.setting.code .insertNode
    have q3 := frame''.u3
    have dfq := frame''.df
    x_run code'' 74
    have cost := reserve_grows cache.some double (show n ≤ 2 ^ 25 by
      have := site.less; simp only [entryLimit] at this; omega)
    rw [rem]
    refine reached ⟨z, arrayCost n, ⟨frame''.copied .refl (fun _ _ => rfl) (by x_keeps)
      (by x_fact), cache'', ⟨k0, k1, pool, ring, extra⟩, list ▸ order, entry'', step'',
      by rwa [count], Spread.refl.trans step' spread, low'', by x_fact⟩⟩

end BtcLean.Impl.ISA.X86.Chain
