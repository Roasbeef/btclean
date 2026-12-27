import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FindNode
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.InsertNode.Open
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.RehashNodes

/-!
# The table of a coin cache before it gets a new entry

Checked claims:

* `insertGrow`: the table is large enough for a new entry. The function has the address of the word
  for the bucket of the entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The function is ready to link the entry `e` into the table with the parts `z`. The table had
the parts `s` at the start. -/
structure InsertReady (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell v : Word)
    (s : CacheShape) (e : Entry) (r : Nat → Word) (m : Memory) (z : CacheShape) (c : Nat)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  held : FrameHeld p lib H cell 96 72 insertSaves insertSame r u heap
  /-- The cache. -/
  cache : CacheAt p H v z heap
  /-- Its keys, its pool, its ring and its entries are the same. -/
  same : z.k0 = s.k0 ∧ z.k1 = s.k1 ∧ z.pool = s.pool ∧ z.ring = s.ring ∧ z.extra = s.extra
  /-- The order of the entries may differ. -/
  order : z.entries.Perm s.entries
  /-- The new entry. -/
  entry : CacheEntryAt p H e heap
  /-- What has changed. -/
  step : Through H H.room (s.ranges v) [(r 2 - 4352#64, 4352)] c m heap
  /-- The cost comes out of the reserve. -/
  cost : c + reserve z.count ≤ reserve s.count
  /-- The ranges of the cache. -/
  spread : Spread H m (s.ranges v) (z.ranges v)
  /-- The other words of the object. -/
  low : Copy m heap v v 56
  /-- The table. -/
  u8 : u 8 = v + 368#64
  /-- The offset of the word for the bucket. -/
  u9 : u 9 = BitVec.ofNat 64 (8 * z.bucketOf e.key)
  /-- The address of this word. -/
  u15 : u 15 = z.array + BitVec.ofNat 64 (8 * z.bucketOf e.key)
  /-- The node. -/
  u18 : u 18 = e.node
  /-- The array. -/
  u19 : u 19 = z.array
  /-- The guard. -/
  u20 : u 20 = cell

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {v cell : Word} {s : CacheShape}
  {e : Entry} {r u : Nat → Word} {m heap : Memory} {c : Nat}

/-- What the function knows after the answer of the growth policy. -/
private theorem insert_asked (site : InsertNodeSite p lib H v s e cell r m)
    (frame : Framed p lib H cell 96 4352 72 insertSaves insertSame [(v + 432#64, 8)] 0 r u m heap) :
    CacheAt p H v s heap ∧ CacheEntryAt p H e heap ∧
      Through H H.room (s.ranges v) [(r 2 - 4352#64, 4352)] 0 m heap ∧ Copy m heap v v 56 := by
  have policy : Part (v + 432#64, 8) (v, 456) := by region
  have pool := site.cache.pool_off
  have step := frame.since
  refine ⟨site.cache.beside (F := []) step.plain (by simp) ?_, site.entry.lone site.blank
    (F := []) step.plain (by simp) ?_, ?_, ?_⟩
  · exact List.forall_mem_cons.mpr ⟨.inr site.off, List.forall_mem_singleton.mpr (.inl .refl)⟩
  · refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_singleton.mpr ?_⟩
    · exact (site.lone_off site.pool_off).mono_right (by region)
    · exact ((site.lone_off pool).mono (table_slice (o := 432) (by omega))).mono_right (by region)
  · refine step.plain.view (F := []) (by simp) (List.forall_mem_cons.mpr
      ⟨⟨_, List.mem_append_right _ (.head _), .refl⟩, List.forall_mem_singleton.mpr
        ⟨_, List.mem_append_left _ (.head _), policy⟩⟩)
  · have low : Part (v, 56) (v, 456) := .head (by omega)
    refine step.copy (taken_part site.cache.taken low) (List.forall_mem_cons.mpr
      ⟨(site.off _ (.head _)).mono_right low, List.forall_mem_singleton.mpr (by region)⟩)

/-- The branch after the look at the word of the bucket. -/
def InsertBranch (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell v : Word)
    (s : CacheShape) (e : Entry) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  ∃ z c, InsertReady p lib H cell v s e r m z c t.regs t.mem ∧
    t.regs 14 = bucketWord t.mem z.array (z.bucketOf e.key) ∧
    t.pc = if t.regs 14 = 0#64 then coreRV64InsertNodeBase + 164#64
      else coreRV64InsertNodeBase + 86#64

set_option maxRecDepth 65536 in
/-- The table does not grow. -/
private theorem insert_same (site : InsertNodeSite p lib H v s e cell r m)
    (frame : Framed p lib H cell 96 4352 72 insertSaves insertSame [(v + 432#64, 8)] 0 r u m heap)
    (u8 : u 8 = v + 368#64) (u9 : u 9 = BitVec.ofNat 64 (s.bucketOf e.key)) (u18 : u 18 = e.node)
    (u20 : u 20 = cell) :
    Leads p lib ⟨coreRV64InsertNodeBase + 72#64, u, heap⟩
      (InsertBranch p lib H cell v s e r m) := by
  obtain ⟨cache, entry, step, low⟩ := insert_asked site frame
  have object := cache.object
  have array := cache.array
  have index := shift_three (s.bucketOf e.key)
  have place := shown_word cache.owned.toShown (CacheShape.bucket_lt cache.some e.key)
  have held := frame.held
  have code' := held.setting.code .insertNode
  rv_run code' 78
  rw [index]
  rv_run code'
  refine .done ⟨s, 0, ⟨held.after .refl (fun _ _ => rfl) (by rv_fact) (by rv_keeps), cache,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, .rfl, entry, step, by omega, .refl, low, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    rfl, rfl⟩
  all_goals dsimp only
  all_goals rv_fact

/-- The table before it grows. -/
theorem InsertNodeSite.rehashSite {w : Nat → Word} {n : Nat}
    (site : InsertNodeSite p lib H v s e cell r m) (setting : CoinSetting p lib H cell heap)
    (cache : CacheAt p H v s heap) (step : Through H H.room (s.ranges v) [(r 2 - 4352#64, 4352)] 0
      m heap) (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = r 2 - 96#64) (w10 : w 10 = v + 368#64)
    (w11 : w 11 = BitVec.ofNat 64 n) (two : 2 ≤ n) (few : n ≤ 4 * s.entries.length + 32)
    (double : 2 * s.count ≤ n) : CacheRehashSite p lib H v s n cell w heap := by
  have stack := site.stack
  have less : s.entries.length < 8388600 := site.less
  have eq : r 2 - 96#64 - 4256#64 = r 2 - 4352#64 := by rw [BitVec.sub_sub]; rfl
  have low : Part (r 2 - 96#64 - 4256#64, 4256) (r 2 - 4352#64, 4352) := by region
  have most : n ≤ 2 ^ 25 := by omega
  have cost := reserve_grows cache.some double most
  refine ⟨setting, w1, ?_, ?_, cache, ?_, w10, w11, two, most, ?_⟩
  · rw [w2]
    region
  · rw [w2]
    exact step.owned (taken_part site.stackTaken low) fun f mem =>
      (site.off f mem).symm.mono_right low
  · rw [w2]
    exact fun f mem => (site.off f mem).mono low
  · obtain ⟨k, room⟩ := site.room
    exact ⟨k, step.room _ (room_fewer (n := reserve s.count - arrayCost n) (by
      rwa [Nat.add_zero, Nat.add_assoc, Nat.add_sub_cancel' (by omega)]))⟩

/-- What the function knows after the table has grown. -/
private theorem insert_rehashed {w : Nat → Word} {n : Nat}
    (site : InsertNodeSite p lib H v s e cell r m) (rs : CacheRehashSite p lib H v s n cell w heap)
    (w2 : w 2 = r 2 - 96#64) (entry : CacheEntryAt p H e heap)
    (step : Through H H.room (s.ranges v) [(r 2 - 4352#64, 4352)] 0 m heap)
    (low : Copy m heap v v 56) (since : Since H s.large ((w 2 - 4256#64, 4256) :: rehashWork v s)
      (arrayCost n) heap out) :
    CacheEntryAt p H e out ∧ Copy m out v v 56 ∧
      Through H H.room (s.ranges v) [(r 2 - 4352#64, 4352)] (arrayCost n) m out ∧
      Copy heap out (r 2 - 96#64) (r 2 - 96#64) 96 := by
  have stack := site.stack
  have eq : r 2 - 96#64 - 4256#64 = r 2 - 4352#64 := by rw [BitVec.sub_sub]; rfl
  have under : Part (r 2 - 4352#64, 4256) (r 2 - 4352#64, 4352) := .head (by omega)
  have frame : Part (r 2 - 96#64, 96) (r 2 - 4352#64, 4352) := by region
  have range := fun q => rs.range (q := q)
  have cache := rs.cache
  rw [w2, eq] at since range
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
  have wide : Through H H.room (s.ranges v) [(r 2 - 4352#64, 4256)] (arrayCost n) heap out :=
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
    · exact (site.lone_off site.pool_off).mono under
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
/-- The table grows. -/
private theorem insert_more {n : Nat} (site : InsertNodeSite p lib H v s e cell r m)
    (frame : Framed p lib H cell 96 4352 72 insertSaves insertSame [(v + 432#64, 8)] 0 r u m heap)
    (u8 : u 8 = v + 368#64) (u11 : u 11 = BitVec.ofNat 64 n) (u18 : u 18 = e.node)
    (u19 : u 19 = outPointHash s.k0 s.k1 e.key) (u20 : u 20 = cell) (two : 2 ≤ n)
    (few : n ≤ 4 * s.entries.length + 32) (double : 2 * s.count ≤ n) :
    Leads p lib ⟨coreRV64InsertNodeBase + 136#64, u, heap⟩
      (InsertBranch p lib H cell v s e r m) := by
  obtain ⟨cache, entry, step, low⟩ := insert_asked site frame
  have held := frame.held
  have u2 := frame.top
  have less : s.entries.length < 8388600 := site.less
  have code' := held.setting.code .insertNode
  obtain ⟨-, -, -, guard, guardFixed, keep, -⟩ := id held.setting.host
  rv_run code'
  have rs {w : Nat → Word} (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = r 2 - 96#64) (w10 w11) :=
    site.rehashSite (n := n) (w := w) held.setting cache step w1 w2 w10 w11 two few double
  rv_heap (leads_rehashNodes (rs (by simp [Btcd.RiscV.put]) (by rv_fact) (by rv_fact)
    (by rv_fact))) with q out same keeps answer
  obtain ⟨⟨b, es, free, rest, links, chunks, order, cache', spread⟩, since⟩ := answer
  obtain ⟨entry', low', step', copy⟩ := insert_rehashed site
    (rs (by simp [Btcd.RiscV.put]) (by rv_fact) (by rv_fact) (by rv_fact)) (by rv_fact) entry step
    low since
  have held' := held.after (w := q) same copy (by rv_fact) (by rv_keeps)
  clear keeps since low held frame copy
  generalize hz : s.rehashed n b es free rest links chunks = z at *
  have parts : z.k0 = s.k0 ∧ z.k1 = s.k1 ∧ z.pool = s.pool ∧ z.ring = s.ring ∧
    z.extra = s.extra ∧ z.count = n ∧ z.entries = es := by
    subst hz
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨k0, k1, pool, ring, extra, count, list⟩ := parts
  have same : z.k0 = s.k0 ∧ z.k1 = s.k1 ∧ z.pool = s.pool ∧ z.ring = s.ring ∧
    z.extra = s.extra := ⟨k0, k1, pool, ring, extra⟩
  have object := cache'.object
  have array := cache'.array
  have number := cache'.count
  have rem := bucket_rem cache' e.key
  rw [k0, k1] at rem
  have index := shift_three (z.bucketOf e.key)
  have place := shown_word cache'.owned.toShown (CacheShape.bucket_lt cache'.some e.key)
  have top := held'.top
  clear code'
  have code' := held'.setting.code .insertNode
  rv_run code' 150
  rw [rem]
  rv_run code' 156
  rw [index]
  rv_run code'
  have cost := reserve_grows cache.some double (by omega)
  refine .done ⟨z, arrayCost n, ⟨held'.after .refl (fun _ _ => rfl) (by rv_fact)
    (by simp only; rv_keeps), cache', same, list ▸ order, entry', step', by rwa [count],
    Spread.refl.trans step spread, low', ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  all_goals dsimp only
  all_goals rv_fact

/-- The function has asked the growth policy, and the table is large enough for the new entry. -/
theorem insertGrow (site : InsertNodeSite p lib H v s e cell r m) :
    Leads p lib ⟨coreRV64InsertNodeBase, r, m⟩ (InsertBranch p lib H cell v s e r m) := by
  refine (insertOpen site).bind fun t hold => ?_
  obtain ⟨at_, frame, answer, u8, u9, u18, u19, u20⟩ := hold
  obtain ⟨_, u, heap⟩ := t
  subst at_
  dsimp only at frame answer u8 u9 u18 u19 u20
  have code' := frame.setting.code .insertNode
  rcases answer with no | ⟨yes, n, two, few, u11, double⟩
  · rv_run code' 72
    exact insert_same site frame u8 u9 u18 u20
  · rv_run code' 136
    rw [ite_eq_right yes]
    exact insert_more site frame u8 u11 u18 u19 u20 two few double

end BtcLean.Impl.ISA.RV64.Chain
