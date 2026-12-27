import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FindNode
import BtcLean.Impl.ISA.RV64.Chain.Go.CopyWords
import BtcLean.Impl.ISA.RV64.WideFixed
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.FindWalk
import BtcLean.Impl.ISA.X86.Chain.MerkleScan

/-!
# The lookup in the hash table of a coin cache in Core on x86-64

`_M_find_before_node` walks through one bucket. It compares the outpoint of each entry and
stops at an entry of another bucket. The hash codes are not in the nodes, so the function
computes the code of each further entry.

Checked claims:

* `outpoint_words`: the code compares two outpoints word by word.
* `leads_findNode`: the function returns the word that leads to the entry of the outpoint, or
  zero if the cache has no such entry.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheShape Entry LeadsTo OutPointAt changes_frozen
  changes_parts copy_head copy_slice equal_hashes frontOf ofNat_zero part_slice shift_three
  shown_eight)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {v fs a b l : Word}
  {s : CacheShape} {o : OutPoint} {r u : Nat → Word} {f g : Flags} {m heap : Memory}
  {x y : Entry} {xs ys mine after : List Entry}

/-- The result of the call. -/
private abbrev Done (v fs : Word) (s : CacheShape) (o : OutPoint) (r : Nat → Word) (f : Flags)
    (m : Memory) : State → Prop :=
  Returned saved ⟨coreAMD64FindNodeBase, r, f, m, fs⟩ [(r 4 - 88#64, 88)] fun q _ =>
    LeadsTo v s o (q 0)

/-- Two outpoints are equal if and only if the four words of the hashes and the numbers are. -/
theorem outpoint_words {i j : OutPoint} (one : OutPointAt (user p) a i heap)
    (two : OutPointAt (user p) b j heap) : j = i ↔
      (readLE heap a 8 = readLE heap b 8 ∧ readLE heap (a + 8#64) 8 = readLE heap (b + 8#64) 8) ∧
      (readLE heap (a + 16#64) 8 = readLE heap (b + 16#64) 8 ∧
        readLE heap (a + 24#64) 8 = readLE heap (b + 24#64) 8) ∧
      (readLE heap (a + 32#64) 4).setWidth 32 = (readLE heap (b + 32#64) 4).setWidth 32 := by
  have words : Copy heap heap a b 32 ↔
      (readLE heap a 8 = readLE heap b 8 ∧ readLE heap (a + 8#64) 8 = readLE heap (b + 8#64) 8) ∧
      readLE heap (a + 16#64) 8 = readLE heap (b + 16#64) 8 ∧
        readLE heap (a + 24#64) 8 = readLE heap (b + 24#64) 8 := by
    constructor
    · intro copy
      refine ⟨⟨read_copied (copy_head copy (by omega)), ?_⟩, ?_, ?_⟩
      · exact read_copied (copy_slice copy (o := 8) (k := 8) (by omega))
      · exact read_copied (copy_slice copy (o := 16) (k := 8) (by omega))
      · exact read_copied (copy_slice copy (o := 24) (k := 8) (by omega))
    · rintro ⟨⟨w0, w1⟩, w2, w3⟩
      refine RV64.Go.copy_words (n := 4) fun k lt => ?_
      interval_cases k
      · simpa using w0
      · exact w1
      · exact w2
      · exact w3
  have numbers : (readLE heap (a + 32#64) 4).setWidth 32 =
      (readLE heap (b + 32#64) 4).setWidth 32 ↔ i.vout = j.vout := by
    rw [one.vout, two.vout, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide),
      BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq,
      BitVec.setWidth_eq]
    exact UInt32.toBitVec_inj
  rw [← and_assoc, ← words, numbers, equal_hashes one.txid two.txid]
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨txid, vout⟩
    obtain ⟨t, n⟩ := i
    obtain ⟨t', n'⟩ := j
    obtain rfl : n = n' := vout
    obtain rfl : t = t' := txid
    rfl

set_option maxRecDepth 65536 in
/-- The return. -/
private theorem finish (site : FindSite p lib H v s o fs r m)
    (frame : FindFrame p fs r u m heap) (u1 : u 1 = l) (result : LeadsTo v s o l) :
    Leads p lib ⟨coreAMD64FindNodeBase + 170#64, u, g, heap, fs⟩ (Done v fs s o r f m) := by
  have link := site.link
  have stack := site.stack
  have top := site.top
  obtain ⟨code, -, -⟩ := site.after frame.changes
  obtain ⟨u4, u15, df, back, s14, s13, s12, s5, s3, sg, changes⟩ := frame
  have ⟨guard, guardFixed, keep, _, _⟩ := site.host
  have code' := code .findNode
  x_run code'
  x_run code'
  x_return
  exact result

set_option maxRecDepth 65536 in
/-- The bucket has no more entries. -/
private theorem missing (site : FindSite p lib H v s o fs r m)
    (frame : FindFrame p fs r u m heap) (none : ∀ e ∈ s.entries, e.key ≠ o) :
    Leads p lib ⟨coreAMD64FindNodeBase + 208#64, u, g, heap, fs⟩ (Done v fs s o r f m) := by
  have stack := site.stack
  have top := site.top
  obtain ⟨code, -, -⟩ := site.after frame.changes
  obtain ⟨u4, u15, df, back, s14, s13, s12, s5, s3, sg, changes⟩ := frame
  have code' := code .findNode
  x_run code' 170
  refine finish (l := 0#64) site ⟨by x_fact, by x_fact, by x_fact, back, s14, s13, s12, s5, s3, sg,
    changes⟩ (by x_fact) (.inl ⟨rfl, none⟩)

set_option maxRecDepth 65536 in
/-- The function compares the outpoint of the entry `x`. -/
private theorem compare (site : FindSite p lib H v s o fs r m)
    (order : s.entries = xs ++ x :: ys)
    (walk : FindWalk p fs v s o r (frontOf v xs) x.node u m heap)
    (go : x.key ≠ o → ∀ w g', FindWalk p fs v s o r (frontOf v xs) x.node w m heap →
      Leads p lib ⟨coreAMD64FindNodeBase + 64#64, w, g', heap, fs⟩ (Done v fs s o r f m)) :
    Leads p lib ⟨coreAMD64FindNodeBase + 115#64, u, g, heap, fs⟩ (Done v fs s o r f m) := by
  have stack := site.stack
  have top := site.top
  obtain ⟨frame, u1, u3, u5, u12, u14⟩ := walk
  obtain ⟨code, cache, point⟩ := site.after frame.changes
  have mem : x ∈ s.entries := by simp [order]
  have entry := cache.entries x mem
  have own : Shown (reads p) 8 (x.node, 120) := entry.own.toShown
  have shown : Shown (reads p) 4 (r 2, 36) := point.shown
  have words := outpoint_words point entry.key
  simp only [BitVec.add_assoc, addLiterals] at words
  have code' := code .findNode
  obtain ⟨u4, u15, df, back, s14, s13, s12, s5, s3, sg, changes⟩ := frame
  have other (no : x.key ≠ o) (w : Nat → Word) (g' : Flags)
      (same : Keeps [1, 3, 4, 5, 12, 14, 15, 48] w u) :
      Leads p lib ⟨coreAMD64FindNodeBase + 64#64, w, g', heap, fs⟩ (Done v fs s o r f m) :=
    go no w g' ⟨⟨by x_fact, by x_fact, by x_fact, back, s14, s13, s12, s5, s3, sg, changes⟩,
      by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
  x_run code' 170 64
  refine leads_branch (fun low => ?_) fun low => other (fun eq => low ?_) _ _ (by x_keeps)
  swap
  · obtain ⟨⟨w0, w1⟩, -, -⟩ := words.mp eq
    exact xor_both.mpr ⟨w1, w0⟩
  have ⟨w1, w0⟩ := xor_both.mp low
  x_run code' 170 64
  refine leads_branch (fun high => ?_) fun high => other (fun eq => high ?_) _ _ (by x_keeps)
  swap
  · obtain ⟨-, ⟨w2, w3⟩, -⟩ := words.mp eq
    exact xor_both.mpr ⟨w3, w2⟩
  have ⟨w3, w2⟩ := xor_both.mp high
  x_run code' 170 64
  refine leads_branch (fun index => ?_) fun index => other (fun eq => index ?_) _ _ (by x_keeps)
  swap
  · exact (words.mp eq).2.2
  have equal : x.key = o := words.mpr ⟨⟨w0, w1⟩, ⟨w2, w3⟩, index⟩
  refine finish (l := frontOf v xs) site
    ⟨by x_fact, by x_fact, by x_fact, back, s14, s13, s12, s5, s3, sg, changes⟩ (by x_fact)
    (.inr ⟨xs, x, ys, order, equal, rfl⟩)

set_option maxRecDepth 65536 in
/-- The function goes on from the entry `x` to the entry `z`. -/
private theorem step {z : Entry} (site : FindSite p lib H v s o fs r m)
    (order : s.entries = xs ++ x :: z :: ys)
    (walk : FindWalk p fs v s o r l x.node u m heap)
    (stop : s.bucketOf z.key ≠ s.bucketOf o → ∀ w g' out, FindFrame p fs r w m out →
      Leads p lib ⟨coreAMD64FindNodeBase + 208#64, w, g', out, fs⟩ (Done v fs s o r f m))
    (go : s.bucketOf z.key = s.bucketOf o → ∀ w g' out,
      FindWalk p fs v s o r x.node z.node w m out →
        Leads p lib ⟨coreAMD64FindNodeBase + 115#64, w, g', out, fs⟩ (Done v fs s o r f m)) :
    Leads p lib ⟨coreAMD64FindNodeBase + 64#64, u, g, heap, fs⟩ (Done v fs s o r f m) := by
  have stack := site.stack
  have top := site.top
  obtain ⟨frame, u1, u3, u5, u12, u14⟩ := walk
  obtain ⟨code, cache, point⟩ := site.after frame.changes
  have here : x ∈ s.entries := by simp [order]
  have mem : z ∈ s.entries := by simp [order]
  have away := cache.node_off mem site.off
  have own : Shown (reads p) 8 (x.node, 120) := (cache.entries x here).own.toShown
  have entry := cache.entries z mem
  have key := entry.key
  have node : Shown (reads p) 8 (z.node, 120) := entry.own.toShown
  have link := (cache.next order).2
  rw [List.map_cons, List.headD_cons] at link
  have live := site.host.live (a := z.node) (by region)
  have object : Shown (reads p) 8 (v, 456) := cache.object.toShown
  have k0 := cache.k0
  have k1 := cache.k1
  have count := cache.count
  have code' := code .findNode
  obtain ⟨u4, u15, df, back, s14, s13, s12, s5, s3, sg, changes⟩ := frame
  x_run code' 115 208
  refine leads_branch (fun zero => absurd zero live) fun _ => ?_
  x_run code' 115 208
  have pushed : Changes [(r 4 - 88#64, 88)] m
      (storeLE 8 heap (r 4 + 18446744073709551552#64) 6942851#64) :=
    changes.trans (by region)
  obtain ⟨code1, cache1, -⟩ := site.after pushed
  have key1 := (cache1.entries z mem).key
  refine leads_after (leads_outPointHash (o := z.key) site.host code1
    ⟨?link, ?df, ?stack, ?top, ?txid, ?bytes, ?vout, ?apart⟩) site.host.keep
    fun q g1 out top1 kept df1 changes1 answer _ => ?back
  case link => x_side
  case df => x_fact
  case stack => simp only [↓readPut, subLiteral]; region
  case top => simp only [↓readPut]; region
  case txid => simp only [↓readPut]; region
  case bytes => simp only [↓readPut]; exact key1.txid
  case vout =>
    have wide := (site.cache.entries z mem).key.vout
    rw [BitVec.add_assoc] at wide
    simp only [↓readPut]
    rw [show z.node + 40#64 = z.node + (8#64 + 32#64) from rfl, wide]
    exact narrow_wide _
  case apart => simp only [↓readPut, subLiteral]; region
  try simp only [↓readPut, addLiterals, subLiteral, BitVec.add_assoc] at top1 changes1 answer
  simp only [↓readPut, readMemory]
  rw [show r 4 + 18446744073709551528#64 = r 4 - 88#64 by bv_omega] at changes1
  have total : Changes [(r 4 - 88#64, 32)] heap out :=
    (show Changes [(r 4 - 88#64, 32)] heap
      (storeLE 8 heap (r 4 + 18446744073709551552#64) 6942851#64) by region).trans
      (changes_parts changes1 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, exists_eq_left]
        region))
  have same : Frozen (user p) heap out :=
    changes_frozen (p := user p) total (by simpa using by region)
  have changes2 : Changes [(r 4 - 88#64, 88)] m out :=
    changes.trans (show Changes [(r 4 - 88#64, 88)] heap out by region)
  obtain ⟨code2, cache2, -⟩ := site.after changes2
  have link2 := (cache2.next order).2
  rw [List.map_cons, List.headD_cons] at link2
  have q3 : q 3 = x.node := by x_fact
  have q5 : q 5 = BitVec.ofNat 64 (s.bucketOf o) := by x_fact
  have q12 : q 12 = r 2 := by x_fact
  have q13 : q 13 = BitVec.ofNat 64 s.count := by x_fact
  have q14 : q 14 = v + 368#64 := by x_fact
  have q15 : q 15 = r 15 := by x_fact
  have q4 : q 4 = r 4 - 56#64 := by rw [top1]; bv_omega
  have slot (a : Word) (gap : Clear [(r 4 - 88#64, 32)] a 8) : readLE out a 8 = readLE heap a 8 :=
    total.read gap
  replace back := (slot (r 4) (by region)).trans back
  replace s14 := (slot (r 4 - 8#64) (by region)).trans s14
  replace s13 := (slot (r 4 - 16#64) (by region)).trans s13
  replace s12 := (slot (r 4 - 24#64) (by region)).trans s12
  replace s5 := (slot (r 4 - 32#64) (by region)).trans s5
  replace s3 := (slot (r 4 - 40#64) (by region)).trans s3
  replace sg : readLE out (r 4 - 48#64) 8 = readLE out (fs + 40#64) 8 :=
    ((slot (r 4 - 48#64) (by region)).trans sg).trans (Frozen.read same site.host.guardFixed).symm
  have code' := code2 .findNode
  have few := cache.few
  have nonzero : ¬BitVec.ofNat 64 s.count = 0#64 := fun zero =>
    absurd (ofNat_zero (by omega) zero) (by have := cache.some; omega)
  have rem : RV64.Chain.outPointHash s.k0 s.k1 z.key % BitVec.ofNat 64 s.count =
      BitVec.ofNat 64 (s.bucketOf z.key) := by
    have := CacheShape.bucket_lt cache.some z.key
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, toNat_small (by omega), toNat_small (by omega), CacheShape.bucketOf]
  have lt := CacheShape.bucket_lt cache.some o
  have lt' := CacheShape.bucket_lt cache.some z.key
  x_run code' 115 208
  rw [rem]
  refine leads_branch (fun same_ => ?_) fun other => ?_
  · have equal := congrArg BitVec.toNat same_
    rw [toNat_small (by omega), toNat_small (by omega)] at equal
    x_run code' 115 208
    refine go equal.symm _ _ _
      ⟨⟨?_, ?_, ?_, back, s14, s13, s12, s5, s3, sg, changes2⟩, ?_, ?_, ?_, ?_, ?_⟩
    all_goals x_fact
  · refine stop (fun eq => other (by rw [eq])) _ _ _
      ⟨?_, ?_, ?_, back, s14, s13, s12, s5, s3, sg, changes2⟩
    all_goals x_fact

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
private theorem over (site : FindSite p lib H v s o fs r m) (order : s.entries = xs ++ [x])
    (walk : FindWalk p fs v s o r l x.node u m heap)
    (stop : ∀ w g', FindFrame p fs r w m heap →
      Leads p lib ⟨coreAMD64FindNodeBase + 208#64, w, g', heap, fs⟩ (Done v fs s o r f m)) :
    Leads p lib ⟨coreAMD64FindNodeBase + 64#64, u, g, heap, fs⟩ (Done v fs s o r f m) := by
  have stack := site.stack
  have top := site.top
  obtain ⟨⟨u4, u15, df, back, s14, s13, s12, s5, s3, sg, changes⟩, u1, u3, u5, u12, u14⟩ := walk
  obtain ⟨code, cache, -⟩ := site.after changes
  have here : x ∈ s.entries := by simp [order]
  have own : Shown (reads p) 8 (x.node, 120) := (cache.entries x here).own.toShown
  have link := (cache.next order).2
  rw [List.map_nil, List.headD_nil] at link
  have code' := code .findNode
  x_run code' 115 208
  refine stop _ _ ⟨?_, ?_, ?_, back, s14, s13, s12, s5, s3, sg, changes⟩
  all_goals x_fact

set_option maxRecDepth 65536 in
/-- The entry `x` has another outpoint. The walk goes on behind it. -/
private theorem onward (site : FindSite p lib H v s o fs r m)
    (order : s.entries = xs ++ x :: (mine ++ after))
    (inside : ∀ e ∈ mine, s.bucketOf e.key = s.bucketOf o)
    (outside : ∀ e ∈ after, s.bucketOf e.key ≠ s.bucketOf o) (none : ∀ e ∈ xs ++ [x], e.key ≠ o)
    (walk : FindWalk p fs v s o r (frontOf v xs) x.node u m heap) :
    Leads p lib ⟨coreAMD64FindNodeBase + 64#64, u, g, heap, fs⟩ (Done v fs s o r f m) := by
  induction mine generalizing xs x u g heap with
  | nil =>
    rw [List.nil_append] at order
    have absent := absent order outside none
    cases after with
    | nil => exact over site order walk fun _ _ frame => missing site frame absent
    | cons z after =>
      exact step site order walk (fun _ _ _ _ frame => missing site frame absent)
        fun eq => absurd eq (outside z (.head _))
  | cons z mine ih =>
    rw [List.cons_append] at order
    refine step site order walk (fun other => absurd (inside z (.head _)) other)
      fun _ w g' out walk => ?_
    have order1 : s.entries = (xs ++ [x]) ++ z :: (mine ++ after) := by simp [order]
    have last : frontOf v (xs ++ [x]) = x.node := by simp [frontOf]
    rw [← last] at walk
    refine compare site order1 walk fun other w g' walk => ?_
    refine ih order1 (fun e mem => inside e (.tail _ mem)) (fun e mem => ?_) walk
    rcases List.mem_append.mp mem with mem | mem
    · exact none e mem
    · rwa [List.mem_singleton.mp mem]

set_option maxRecDepth 65536 in
/-- `_M_find_before_node` returns the word that leads to the entry of the outpoint at `rdx` in
the table at `rdi`. `rsi` is the bucket of the outpoint. -/
theorem leads_findNode (site : FindSite p lib H v s o fs r m) (r7 : r 7 = v + 368#64)
    (r6 : r 6 = BitVec.ofNat 64 (s.bucketOf o)) :
    Leads p lib ⟨coreAMD64FindNodeBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64FindNodeBase, r, f, m, fs⟩ [(r 4 - 88#64, 88)] fun q _ =>
        LeadsTo v s o (q 0)) := by
  have site' := site
  obtain ⟨host, code, link, df, stack, top, taken, cache, off, point, pointOff⟩ := site'
  have guard := host.guard
  have guardFixed := host.guardFixed
  have object : Shown (reads p) 8 (v, 456) := cache.object.toShown
  have array := cache.array
  have few := cache.few
  have lt := CacheShape.bucket_lt cache.some o
  obtain ⟨before, mine, after, order, inside, outside, first⟩ := cache.bucket o
  have place : Shown (reads p) 8 (s.array + BitVec.ofNat 64 (8 * s.bucketOf o), 8) :=
    shown_eight cache.owned.toShown lt
  have away : Apart (r 4 - 88#64, 96) (s.array + BitVec.ofNat 64 (8 * s.bucketOf o), 8) :=
    (cache.array_off off).mono_right (part_slice (by omega))
  have offObject := off _ (.head _)
  have index := shift_three (s.bucketOf o)
  have code' := code .findNode
  x_run code' 115 208
  cases mine with
  | nil =>
    have none : ∀ e ∈ s.entries, e.key ≠ o := fun e mem same =>
      outside e (by simpa [order] using mem) (by rw [same])
    rw [ite_eq_left (rfl : ([] : List Entry) = []), ite_eq_left (rfl : (0#64 : Word) = 0#64)]
    refine missing site ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ none
    all_goals x_fact
  | cons x mine =>
    rw [ite_eq_right (List.cons_ne_nil _ _)] at first ⊢
    rw [List.cons_append] at order
    obtain ⟨front, -, frontOff⟩ := cache.front order
    have live := host.live (a := frontOf v before) (by
      have : Shown (reads p) 8 (frontOf v before, 8) := front.toShown
      region)
    have own : Shown (reads p) 8 (x.node, 120) := (cache.entries x (by simp [order])).own.toShown
    have link := (cache.next order).1
    refine leads_branch (fun zero => absurd zero live) fun _ => ?_
    have frontAway := frontOff _ off
    have front : Shown (reads p) 8 (frontOf v before, 8) := front.toShown
    x_run code' 115 208
    refine compare site order (u := _) ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_⟩ fun other w g' walk => ?_
    rotate_right
    · refine onward site order (fun e mem => inside e (.tail _ mem))
        (fun e mem => outside e (List.mem_append_right _ mem)) (fun e mem => ?_) walk
      rcases List.mem_append.mp mem with mem | mem
      · exact fun same => outside e (List.mem_append_left _ mem) (by rw [same])
      · rwa [List.mem_singleton.mp mem]
    all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain
