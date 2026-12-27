import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FindSite
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FindWalk
import BtcLean.Impl.ISA.RV64.Chain.MerkleScan
import BtcLean.Impl.ISA.RV64.Chain.TimeArray

/-!
# The lookup in the hash table of a coin cache in Core on RV64

`_M_find_before_node` walks through one bucket. It compares the outpoint of each entry and
stops at an entry of another bucket. The hash codes are not in the nodes, so the function
computes the code of each further entry.

Checked claims:

* `leads_findNode`: the function returns the word that leads to the entry of the outpoint, or
  zero if the cache has no such entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {v cell a l : Word}
  {s : CacheShape} {o : OutPoint} {r u : Nat → Word} {m heap : Memory} {x y : Entry}
  {xs ys mine after : List Entry}

/-- The word that leads to the entries behind `xs`. -/
abbrev frontOf (v : Word) (xs : List Entry) : Word := (xs.map Entry.node).getLastD (v + 408#64)

/-- The word that leads to the entry of the outpoint `o`. The result is zero if the cache has
no such entry. -/
def LeadsTo (v : Word) (s : CacheShape) (o : OutPoint) (a : Word) : Prop :=
  a = 0#64 ∧ (∀ e ∈ s.entries, e.key ≠ o) ∨
    ∃ xs e ys, s.entries = xs ++ e :: ys ∧ e.key = o ∧ a = frontOf v xs

/-- The result of the call. -/
private abbrev Done (v : Word) (s : CacheShape) (o : OutPoint) (r : Nat → Word) (m : Memory) :
    State → Prop :=
  Returned ⟨coreRV64FindNodeBase, r, m⟩ [(r 2 - 4176#64, 4176)] fun q _ => LeadsTo v s o (q 10)

set_option maxRecDepth 65536 in
/-- The return. -/
private theorem finish (site : FindSite p lib H v s o cell r m)
    (frame : FindFrame p lib H cell r u m heap) (u18 : u 18 = l) (result : LeadsTo v s o l) :
    Leads p lib ⟨coreRV64FindNodeBase + 126#64, u, heap⟩ (Done v s o r m) := by
  have link := site.link
  have stack := site.stack
  obtain ⟨setting, u2, kept, u21, s1, s8, s9, s18, s19, s20, s21, sg, changes⟩ := frame
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id setting.host
  have code' := setting.code .findNode
  rv_run code'
  rv_run code'
  rv_return
  exact result

set_option maxRecDepth 65536 in
/-- The bucket has no more entries. -/
private theorem missing (site : FindSite p lib H v s o cell r m)
    (frame : FindFrame p lib H cell r u m heap) (none : ∀ e ∈ s.entries, e.key ≠ o) :
    Leads p lib ⟨coreRV64FindNodeBase + 158#64, u, heap⟩ (Done v s o r m) := by
  obtain ⟨setting, u2, kept, u21, s1, s8, s9, s18, s19, s20, s21, sg, changes⟩ := frame
  have code' := setting.code .findNode
  rv_run code' 126
  refine finish (l := 0#64) site ⟨setting, ?_, ?_, ?_, s1, s8, s9, s18, s19, s20, s21, sg, changes⟩
    ?_ (.inl ⟨rfl, none⟩)
  all_goals rv_fact

/-- Two outpoints in memory are equal if and only if the hashes and the loaded numbers are. The
program may load the numbers after a call. -/
theorem points_equal {a b : Word} {i j : OutPoint} (one : OutPointAt p a i m)
    (two : OutPointAt p b j m) (one' : OutPointAt p a i heap) (two' : OutPointAt p b j heap) :
    j = i ↔ Copy m m a b 32 ∧
      BitVec.signExtend 64 (BitVec.setWidth 32 (readLE heap (a + 32#64) 4)) =
        BitVec.signExtend 64 (BitVec.setWidth 32 (readLE heap (b + 32#64) 4)) := by
  rw [equal_hashes one.txid two.txid, one'.vout, two'.vout]
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨same, eq⟩
    obtain ⟨t, n⟩ := i
    obtain ⟨t', n'⟩ := j
    have eq : n.toBitVec = n'.toBitVec := by
      generalize n.toBitVec = a at eq
      generalize n'.toBitVec = b at eq
      bv_decide
    obtain rfl : n = n' := UInt32.toBitVec_inj.mp eq
    obtain rfl : t = t' := same
    rfl

set_option maxRecDepth 65536 in
/-- The function compares the outpoint of the entry `x`. -/
private theorem compare (site : FindSite p lib H v s o cell r m)
    (order : s.entries = xs ++ x :: ys)
    (walk : FindWalk p lib H v s o cell r (frontOf v xs) x.node u m heap)
    (go : x.key ≠ o → ∀ w out, FindWalk p lib H v s o cell r (frontOf v xs) x.node w m out →
      Leads p lib ⟨coreRV64FindNodeBase + 60#64, w, out⟩ (Done v s o r m)) :
    Leads p lib ⟨coreRV64FindNodeBase + 96#64, u, heap⟩ (Done v s o r m) := by
  have link := site.link
  have stack := site.stack
  have pointOff := site.pointOff
  have shown := site.point.shown
  obtain ⟨⟨setting, u2, kept, u21, s1, s8, s9, s18, s19, s20, s21, sg, changes⟩, cache, point, u8,
    u9, u18, u19, u20⟩ := walk
  have mem : x ∈ s.entries := by simp [order]
  have entry := cache.entries x mem
  have own := entry.own
  have key := entry.key
  have before := point
  have off := cache.node_off mem site.off
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id setting.host
  have code' := setting.code .findNode
  rv_run code'
  rv_call (leads_equalBytes (n := 32) (al := 1) (be := 1) setting.compare)
    with q out changes1 answer
  have changes2 : Changes [(r 2 - 4176#64, 4176)] m out := by rv_fact
  obtain ⟨setting, cache, point⟩ := site.after changes2
  have equal := points_equal before key site.point (site.cache.entries x mem).key
  simp only [BitVec.add_assoc, addLiterals] at equal
  have code' := setting.code .findNode
  have back (other : x.key ≠ o) (w : Nat → Word) (w2 : w 2 = r 2 - 80#64)
      (same : Keeps [3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] w u) :
      Leads p lib ⟨coreRV64FindNodeBase + 60#64, w, out⟩ (Done v s o r m) := by
    refine go other w out ⟨⟨setting, w2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, cache, point,
      ?_, ?_, ?_, ?_, ?_⟩
    all_goals rv_fact
  rv_run code' 60
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have hash := answer.1.mp yes
    rv_run code' 60 126
    refine leads_branch (fun yes => ?_) fun no => ?_
    · refine finish (l := frontOf v xs) site
        ⟨setting, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
        (.inr ⟨xs, x, ys, order, equal.mpr ⟨hash, yes⟩, rfl⟩)
      all_goals rv_fact
    · exact back (fun eq => no (equal.mp eq).2) _ (by rv_fact) (by rv_keeps)
  · exact back (fun eq => no (answer.1.mpr (equal.mp eq).1)) q (by rv_fact) (by rv_keeps)

/-- The remainder that selects the bucket. -/
theorem bucket_rem (cache : CacheAt p H v s m) (o : OutPoint) :
    remainder false (outPointHash s.k0 s.k1 o) (BitVec.ofNat 64 s.count) =
      BitVec.ofNat 64 (s.bucketOf o) := by
  have some := cache.some
  have few := cache.few
  have lt := CacheShape.bucket_lt some o
  have nonzero : ¬BitVec.ofNat 64 s.count = 0 := fun zero =>
    absurd (ofNat_zero (by omega) zero) (by omega)
  rw [remainder, ite_eq_right nonzero, ite_eq_right Bool.false_ne_true]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.umod_eq, BitVec.toNat_umod, toNat_small (by omega), toNat_small (by omega),
    CacheShape.bucketOf]

/-- The word that leads to an entry, and the entry after it. -/
theorem CacheAt.next (cache : CacheAt p H v s m) (order : s.entries = xs ++ x :: ys) :
    readLE m (frontOf v xs) 8 = x.node ∧ readLE m x.node 8 = (ys.map Entry.node).headD 0#64 := by
  obtain ⟨slot, row, -⟩ := cache.row
  exact row.chain.next (by simp [CacheShape.nodes, order])

/-- The word that leads to the entries behind `xs` belongs to the object or to a node. -/
theorem CacheAt.front (cache : CacheAt p H v s m) (order : s.entries = xs ++ ys) :
    Owned p.readable p.writable 8 (frontOf v xs, 8) ∧ H.Owned m (frontOf v xs) 8 ∧
      ∀ q, (∀ f ∈ s.ranges v, Apart q f) → Apart q (frontOf v xs, 8) := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨zs, z, rfl⟩
  · have object := cache.object
    refine ⟨by simp only [frontOf, List.map_nil, List.getLastD_nil]; region,
      taken_part cache.taken (part_slice (o := 408) (k := 8) (by omega)), fun q off => ?_⟩
    exact (off _ (.head _)).mono_right (part_slice (o := 408) (k := 8) (by omega))
  · have mem : z ∈ s.entries := by simp [order]
    have same : frontOf v (zs.concat z) = z.node := by simp [frontOf]
    have own := (cache.entries z mem).own
    rw [same]
    exact ⟨by region, taken_part (cache.entries z mem).taken (.head (by omega)), fun q off =>
      (cache.node_off mem off).mono_right (.head (by omega))⟩

set_option maxRecDepth 65536 in
/-- The function goes on from the entry `x` to the entry `z`. -/
private theorem step {z : Entry} (site : FindSite p lib H v s o cell r m)
    (order : s.entries = xs ++ x :: z :: ys)
    (walk : FindWalk p lib H v s o cell r l x.node u m heap) {post : State → Prop}
    (stop : s.bucketOf z.key ≠ s.bucketOf o → ∀ l w out,
      FindWalk p lib H v s o cell r l x.node w m out →
        Leads p lib ⟨coreRV64FindNodeBase + 158#64, w, out⟩ post)
    (go : s.bucketOf z.key = s.bucketOf o → ∀ w out,
      FindWalk p lib H v s o cell r x.node z.node w m out →
        Leads p lib ⟨coreRV64FindNodeBase + 96#64, w, out⟩ post) :
    Leads p lib ⟨coreRV64FindNodeBase + 60#64, u, heap⟩ post := by
  have stack := site.stack
  obtain ⟨⟨setting, u2, kept, u21, s1, s8, s9, s18, s19, s20, s21, sg, changes⟩, cache, point, u8,
    u9, u18, u19, u20⟩ := walk
  have here : x ∈ s.entries := by simp [order]
  have mem : z ∈ s.entries := by simp [order]
  have away := cache.node_off mem site.off
  have own := (cache.entries x here).own
  have entry := cache.entries z mem
  have key := entry.key
  have node := entry.own
  have link := (cache.next order).2
  rw [List.map_cons, List.headD_cons] at link
  have live := setting.host.live (a := z.node) (by have := node.toShown; region)
  have object := cache.object
  have k0 := cache.k0
  have k1 := cache.k1
  have count := cache.count
  have rem := bucket_rem cache z.key
  have lt := CacheShape.bucket_lt cache.some o
  have lt' := CacheShape.bucket_lt cache.some z.key
  have few := cache.few
  have vout : BitVec.signExtend 64 (BitVec.setWidth 32 (readLE m (z.node + 40#64) 4)) =
      BitVec.signExtend 64 (BitVec.setWidth 32 (readLE heap (z.node + 8#64 + 32#64) 4)) := by
    rw [key.vout, ← (site.cache.entries z mem).key.vout, BitVec.add_assoc]
    rfl
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id setting.host
  have code' := setting.code .findNode
  rv_run code' 96 158
  refine leads_branch (fun zero => absurd zero live) fun _ => ?_
  rv_run code' 96 158
  rv_call (leads_keyHash (o := z.key) setting) with q out changes1 answer
  have changes2 : Changes [(r 2 - 4176#64, 4176)] m out := by rv_fact
  obtain ⟨setting, cache, point⟩ := site.after changes2
  have link := (cache.next order).2
  rw [List.map_cons, List.headD_cons] at link
  have code' := setting.code .findNode
  rv_run code' 96 158
  rw [rem]
  refine leads_branch (fun same => ?_) fun other => ?_
  · rv_run code' 96 158
    refine go ((ofNat_same (by omega) (by omega)).mp same).symm _ _ ⟨⟨setting, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, cache, point, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rv_fact
  · refine stop (fun eq => other (by rw [eq]))
    (BitVec.ofNat 64 s.count) _ _ ⟨⟨setting, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, cache,
    point,
      ?_, ?_, ?_, ?_, ?_⟩
    all_goals rv_fact

/-- An outpoint that no entry of its bucket has is not in the cache. -/
private theorem absent (order : s.entries = xs ++ x :: after)
    (outside : ∀ e ∈ after, s.bucketOf e.key ≠ s.bucketOf o) (none : ∀ e ∈ xs ++ [x], e.key ≠ o) :
    ∀ e ∈ s.entries, e.key ≠ o := by
  intro e mem same
  rw [order, ← List.singleton_append, ← List.append_assoc] at mem
  rcases List.mem_append.mp mem with mem | mem
  · exact none e mem same
  · exact outside e mem (by rw [same])

set_option maxRecDepth 65536 in
/-- The entry `x` is the last one of the list. -/
private theorem over (order : s.entries = xs ++ [x])
    (walk : FindWalk p lib H v s o cell r l x.node u m heap) {post : State → Prop}
    (stop : ∀ w, FindWalk p lib H v s o cell r l x.node w m heap →
      Leads p lib ⟨coreRV64FindNodeBase + 158#64, w, heap⟩ post) :
    Leads p lib ⟨coreRV64FindNodeBase + 60#64, u, heap⟩ post := by
  have walk' := walk
  obtain ⟨⟨setting, u2, kept, u21, s1, s8, s9, s18, s19, s20, s21, sg, changes⟩, cache, point, u8,
    u9, u18, u19, u20⟩ := walk'
  have here : x ∈ s.entries := by simp [order]
  have own := (cache.entries x here).own
  have link := (cache.next order).2
  rw [List.map_nil, List.headD_nil] at link
  have code' := setting.code .findNode
  rv_run code' 158
  refine stop _ ⟨⟨setting, ?_, ?_, ?_, s1, s8, s9, s18, s19, s20, s21, sg, changes⟩, cache, point,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals rv_fact

/-- The entry `x` has another outpoint. The walk goes on behind it. -/
private theorem onward (site : FindSite p lib H v s o cell r m)
    (order : s.entries = xs ++ x :: (mine ++ after))
    (inside : ∀ e ∈ mine, s.bucketOf e.key = s.bucketOf o)
    (outside : ∀ e ∈ after, s.bucketOf e.key ≠ s.bucketOf o) (none : ∀ e ∈ xs ++ [x], e.key ≠ o)
    (walk : FindWalk p lib H v s o cell r (frontOf v xs) x.node u m heap) :
    Leads p lib ⟨coreRV64FindNodeBase + 60#64, u, heap⟩ (Done v s o r m) := by
  induction mine generalizing xs x u heap with
  | nil =>
    rw [List.nil_append] at order
    have absent := absent order outside none
    cases after with
    | nil => exact over order walk fun _ walk => missing site walk.toFindFrame absent
    | cons z after =>
      exact step site order walk
        (fun _ _ _ _ walk => missing site walk.toFindFrame absent) fun eq =>
        absurd eq (outside z (.head _))
  | cons z mine ih =>
    rw [List.cons_append] at order
    refine step site order walk (fun other => absurd (inside z (.head _)) other)
      fun _ w out walk => ?_
    have order1 : s.entries = (xs ++ [x]) ++ z :: (mine ++ after) := by simp [order]
    have last : frontOf v (xs ++ [x]) = x.node := by simp [frontOf]
    rw [← last] at walk
    refine compare site order1 walk fun other w out walk => ?_
    refine ih order1 (fun e mem => inside e (.tail _ mem)) (fun e mem => ?_) walk
    rcases List.mem_append.mp mem with mem | mem
    · exact none e mem
    · rwa [List.mem_singleton.mp mem]

/-- The entries of a bucket. -/
theorem CacheAt.bucket (cache : CacheAt p H v s m) (o : OutPoint) :
    ∃ before mine after : List Entry, s.entries = before ++ (mine ++ after) ∧
      (∀ e ∈ mine, s.bucketOf e.key = s.bucketOf o) ∧
      (∀ e ∈ before ++ after, s.bucketOf e.key ≠ s.bucketOf o) ∧
      readLE m (s.array + BitVec.ofNat 64 (8 * s.bucketOf o)) 8 =
        if mine = [] then 0#64 else frontOf v before := by
  obtain ⟨slot, row, place⟩ := cache.row
  obtain ⟨before, mine, after, order, inside, outside, first⟩ :=
    row.bucket (CacheShape.bucket_lt cache.some o)
  rw [List.append_assoc] at order
  obtain ⟨before, both, eq, rfl, two⟩ := List.map_eq_append_iff.mp order
  obtain ⟨mine, after, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp two
  refine ⟨before, mine, after, eq, fun e mem => ?_, fun e mem => ?_, ?_⟩
  · rw [← place e (by simp [eq, mem])]
    exact inside _ (List.mem_map_of_mem mem)
  · rw [← place e (by simp only [eq, List.mem_append] at mem ⊢; tauto)]
    exact outside _ (by rw [← List.map_append]; exact List.mem_map_of_mem mem)
  · rw [first]
    simp

/-- A word of an array. -/
theorem shown_eight {read : Word → Prop} {b : Word} {n i : Nat} (own : Shown read 8 (b, 8 * n))
    (lt : i < n) : Shown read 8 (b + BitVec.ofNat 64 (8 * i), 8) := by
  refine ⟨?_, own.read.field (8 * i) 8 (by omega)⟩
  have := own.aligned
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this ⊢
  omega

set_option maxRecDepth 65536 in
/-- `_M_find_before_node` returns the word that leads to the entry of the outpoint at A2 in the
table A0. A1 is the bucket of the outpoint. -/
theorem leads_findNode (site : FindSite p lib H v s o cell r m) (r10 : r 10 = v + 368#64)
    (r11 : r 11 = BitVec.ofNat 64 (s.bucketOf o)) :
    Leads p lib ⟨coreRV64FindNodeBase, r, m⟩
      (Returned ⟨coreRV64FindNodeBase, r, m⟩ [(r 2 - 4176#64, 4176)] fun q _ =>
        LeadsTo v s o (q 10)) := by
  have site' := site
  obtain ⟨setting, link, stack, stackTaken, cache, off, point, pointOff⟩ := site'
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id setting.host
  have object := cache.object
  have array := cache.array
  have few := cache.few
  have lt := CacheShape.bucket_lt cache.some o
  obtain ⟨before, mine, after, order, inside, outside, first⟩ := cache.bucket o
  have place := shown_eight cache.owned.toShown lt
  have away : Apart (r 2 - 4176#64, 4176) (s.array + BitVec.ofNat 64 (8 * s.bucketOf o), 8) :=
    (cache.array_off off).mono_right (part_slice (by omega))
  have offObject := off _ (.head _)
  have index := shift_three (s.bucketOf o)
  have code' := setting.code .findNode
  cases mine with
  | nil =>
    rw [ite_eq_left rfl] at first
    have none : ∀ e ∈ s.entries, e.key ≠ o := fun e mem same =>
      outside e (by simpa [order] using mem) (by rw [same])
    rv_run code' 158
    refine missing site (site.walks ?_ fun setting cache point =>
      ⟨setting, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩) none
    all_goals rv_fact
  | cons x mine =>
    rw [ite_eq_right (List.cons_ne_nil _ _)] at first
    rw [List.cons_append] at order
    have link := (cache.next order).1
    have own := (cache.entries x (by simp [order])).own
    obtain ⟨front, -, frontOff⟩ := cache.front order
    have frontAway := frontOff _ off
    have live := setting.host.live (a := frontOf v before) (by have := front.toShown; region)
    rv_run code' 96 158
    refine leads_branch (fun zero => absurd zero live) fun _ => ?_
    rv_run code' 96
    refine compare site order (site.walks ?_ fun setting cache point =>
      ⟨⟨setting, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, cache, point,
      ?_, ?_, ?_, ?_, ?_⟩)
      fun other w out walk => ?_
    rotate_right
    · refine onward site order (fun e mem => inside e (.tail _ mem))
        (fun e mem => outside e (List.mem_append_right _ mem)) (fun e mem => ?_) walk
      rcases List.mem_append.mp mem with mem | mem
      · exact fun same => outside e (List.mem_append_left _ mem) (by rw [same])
      · rwa [List.mem_singleton.mp mem]
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
