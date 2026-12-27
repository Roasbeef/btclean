import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.RemoveNode.Cut

/-!
# The writes to the hash table for a removed entry

Checked claims:

* `removeCut`: the function has taken the entry out of the hash table.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {v cell : Word} {s : CacheShape}
  {xs ys : List Entry} {x y : Entry} {r u w : Nat → Word} {m heap out : Memory}

set_option maxRecDepth 65536 in
/-- The entry is the last one of the list. -/
private theorem cut_last (site : RemoveNodeSite p lib H v s xs x [] cell r m)
    (now : RemoveOpened p lib H cell v s xs x [] r m u heap) :
    Leads p lib ⟨coreRV64RemoveNodeBase + 56#64, u, heap⟩
      (Reached (coreRV64RemoveNodeBase + 110#64) (RemoveCut p lib H cell v s xs x [] r m)) := by
  have cache := site.cache
  have zone := site.near
  have lt := CacheShape.bucket_lt cache.some x.key
  have near := last_near (v + 408#64) (xs.map Entry.node)
  have finish := fun S out w => removeCut_of (S := S) (out := out) (w := w) site now
  have setting := now.held.setting
  obtain ⟨held, before, u8, u9, u10, u12, u14, u15, u18, u19, u20, u21, u22⟩ := now
  have next : readLE heap x.node 8 = 0#64 := by
    refine (read_copied (changes_copy before (List.forall_mem_singleton.mpr
      ((cache.node_off site.mem site.off).mono_right (.head (by omega)))))).trans
        (cache.next site.order).2
  have mem1 : frontOf v xs ∈ (v + 408#64) :: (xs.map Entry.node ++ [x.node]) := by
    simp only [List.mem_cons, List.mem_append] at near ⊢
    tauto
  have memX : x.node ∈ (v + 408#64) :: (xs.map Entry.node ++ [x.node]) := by simp
  have other : frontOf v xs ≠ x.node := fun eq => by
    have once := zone.once
    rw [← List.cons_append, List.nodup_append] at once
    exact once.2.2 _ near _ (.head _) eq
  have gap := zone.two mem1 memX other
  have place := zone.place lt
  have ownA := zone.own _ mem1
  have ownL := zone.own _ (.head _)
  have ownX := zone.own _ memX
  have offA := zone.away mem1 lt
  have offX := zone.away memX lt
  have offL := zone.away (.head _) lt
  have offLX := zone.two (.head _) memX fun eq => (List.nodup_cons.mp zone.once).1 (by simp [eq])
  clear before zone
  generalize frontOf v xs = a at *
  simp only [List.map_nil, List.headD_nil] at *
  have code' := setting.code .removeNode
  by_cases first : bucketWord m s.array (s.bucketOf x.key) = a
  · rv_run code' 110
    rw [ite_eq_left first]
    rv_run code' 110
    rv_run code' 110
    refine leads_branch (fun start => ?_) fun later => ?_
    · subst start
      rv_run code' 110
      refine leads_pause (known := fun out => Changes [(v + 408#64, 8),
        bucketCell s.array (s.bucketOf x.key)] heap out ∧ readLE out (v + 408#64) 8 = 0#64 ∧
        bucketWord out s.array (s.bucketOf x.key) = 0#64) ?_ ?_
      · simp only [bucketWord, bucketCell]
        refine ⟨?_, ?_, ?_⟩ <;> rv_fact
        all_goals simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
      rintro out ⟨changes, link, gone⟩
      refine reached (finish _ out _ changes ?_ link (by simp) (fun _ _ => gone) (by rv_fact) ?_
        (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
      · simp [first]
      · rv_keeps
    · rv_run code' 110
      refine leads_pause (known := fun out => Changes [(a, 8),
        bucketCell s.array (s.bucketOf x.key)] heap out ∧ readLE out a 8 = 0#64 ∧
        bucketWord out s.array (s.bucketOf x.key) = 0#64) ?_ ?_
      · simp only [bucketWord, bucketCell]
        refine ⟨?_, ?_, ?_⟩ <;> rv_fact
        all_goals simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
      rintro out ⟨changes, link, gone⟩
      refine reached (finish _ out _ changes ?_ link (by simp) (fun _ _ => gone) (by rv_fact) ?_
        (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
      · simp [first]
      · rv_keeps
  · rv_run code' 110
    rw [ite_eq_right first]
    rv_run code' 110
    rv_run code' 110
    refine leads_pause (known := fun out => Changes [(a, 8)] heap out ∧
      readLE out a 8 = 0#64) ?_ ?_
    · refine ⟨?_, ?_⟩ <;> rv_fact
    rintro out ⟨changes, link⟩
    refine reached (finish _ out _ changes (by simp) link (by simp) (fun no => absurd no first)
      (by rv_fact) ?_ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
    rv_keeps

set_option maxRecDepth 65536 in
/-- Another entry follows. -/
private theorem cut_middle (site : RemoveNodeSite p lib H v s xs x (y :: ys) cell r m)
    (now : RemoveOpened p lib H cell v s xs x (y :: ys) r m u heap) :
    Leads p lib ⟨coreRV64RemoveNodeBase + 56#64, u, heap⟩
      (Reached (coreRV64RemoveNodeBase + 110#64)
        (RemoveCut p lib H cell v s xs x (y :: ys) r m)) := by
  have cache := site.cache
  have stack := site.stack
  have zone := site.near
  have ltX := CacheShape.bucket_lt cache.some x.key
  have ltY := CacheShape.bucket_lt cache.some y.key
  have near := last_near (v + 408#64) (xs.map Entry.node)
  have finish := fun S out w => removeCut_of (S := S) (out := out) (w := w) site now
  have setting := now.held.setting
  have top := now.held.top
  obtain ⟨held, before, u8, u9, u10, u12, u14, u15, u18, u19, u20, u21, u22⟩ := now
  have inside : y ∈ s.entries := by simp [site.order]
  have entry := cache.entries y inside
  have own := entry.own
  have object := cache.object
  have objectOff := site.off _ (.head _)
  have nodeOff := cache.node_off inside site.off
  have next : readLE heap x.node 8 = y.node := by
    refine (read_copied (changes_copy before (List.forall_mem_singleton.mpr
      ((cache.node_off site.mem site.off).mono_right (.head (by omega)))))).trans
        (cache.next site.order).2
  have key : OutPointAt p (y.node + 8#64) y.key heap :=
    entry.key.copied (changes_copy before (List.forall_mem_singleton.mpr
      (nodeOff.mono_right (part_slice (o := 8) (by omega)))))
  have k0 : readLE heap (v + 368#64) 8 = s.k0 := Eq.trans (by rv_fact) cache.k0
  have k1 : readLE heap (v + 376#64) 8 = s.k1 := Eq.trans (by rv_fact) cache.k1
  have array : readLE heap (v + 392#64) 8 = s.array := Eq.trans (by rv_fact) cache.array
  have count : readLE heap (v + 400#64) 8 = BitVec.ofNat 64 s.count :=
    Eq.trans (by rv_fact) cache.count
  have memA : frontOf v xs ∈ (v + 408#64) :: (xs.map Entry.node ++
      x.node :: (y :: ys).map Entry.node) := by
    simp only [List.mem_cons, List.mem_append] at near ⊢
    tauto
  have memX : x.node ∈ (v + 408#64) :: (xs.map Entry.node ++
      x.node :: (y :: ys).map Entry.node) := by simp
  have memY : y.node ∈ (v + 408#64) :: (xs.map Entry.node ++
      x.node :: (y :: ys).map Entry.node) := by simp
  have other : frontOf v xs ≠ x.node := fun eq => by
    have once := zone.once
    rw [← List.cons_append, List.nodup_append] at once
    exact once.2.2 _ near _ (.head _) eq
  have some := zone.live _ memY
  have gap := zone.two memA memX other
  have placeX := zone.place ltX
  have placeY := zone.place ltY
  have ownA := zone.own _ memA
  have ownL := zone.own _ (.head _)
  have ownX := zone.own _ memX
  have offA := zone.away memA ltX
  have offA2 := zone.away memA ltY
  have offX := zone.away memX ltX
  have offX2 := zone.away memX ltY
  have offL := zone.away (.head _) ltX
  have offL2 := zone.away (.head _) ltY
  have offLX := zone.two (.head _) memX fun eq => (List.nodup_cons.mp zone.once).1 (by simp [eq])
  have near2 := fun differ => zone.between (i := s.bucketOf y.key) (j := s.bucketOf x.key) differ
    ltY ltX
  have few := cache.few
  have offB (o : OutPoint) : Apart (r 2 - 192#64, 192) (bucketCell s.array (s.bucketOf o)) :=
    (cache.array_off site.off).mono_right (part_slice (by
      have := CacheShape.bucket_lt cache.some o
      omega))
  have offBX := offB x.key
  have offBY := offB y.key
  have offS := (cache.node_off site.mem site.off).mono_right (Part.head (n := 120) (k := 8)
    (by omega))
  have word : readLE heap (s.array + BitVec.ofNat 64 (8 * s.bucketOf x.key)) 8 =
      bucketWord m s.array (s.bucketOf x.key) :=
    read_copied (changes_copy before (List.forall_mem_singleton.mpr offBX))
  have offSA : Apart (r 2 - 192#64, 192) (frontOf v xs, 8) := (cache.front site.order).2.2 _
    site.off
  have rem := bucket_rem cache y.key
  have index := shift_three (s.bucketOf y.key)
  have small (i j : Nat) (one : i < s.count) (two : j < s.count)
      (eq : BitVec.ofNat 64 i = BitVec.ofNat 64 j) : j = i := by
    have := congrArg BitVec.toNat eq
    rwa [toNat_small (by omega), toNat_small (by omega), eq_comm] at this
  obtain ⟨-, -, -, guard, guardFixed, keep, -⟩ := id setting.host
  clear before zone
  generalize frontOf v xs = a at *
  simp only [List.map_cons, List.headD_cons] at *
  have code' := setting.code .removeNode
  by_cases first : bucketWord m s.array (s.bucketOf x.key) = a
  · rw [first] at word
    rv_run code' 110
    rw [ite_eq_left first]
    rv_run code' 110
    rw [ite_eq_right some]
    rv_run code'
    rv_call (leads_keyHash (o := y.key) setting) with q mid after answer
    rv_run code' 230
    rw [rem]
    rv_run code' 104 110
    refine leads_branch (fun same => ?_) fun no => ?_
    · have same := small _ _ ltX ltY same
      rv_run code' 110
      refine leads_pause (known := fun out => Changes [(r 2 - 192#64, 96), (a, 8)] heap out ∧
        readLE out a 8 = y.node) ?_ ?_
      · refine ⟨?_, ?_⟩ <;> rv_fact
      rintro out ⟨changes, link⟩
      refine reached (finish _ out _ changes (by simp) link (by simp [same])
        (fun _ all => absurd same (all y rfl)) (by rv_fact) ?_ (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact))
      rv_keeps
    · have differ : s.bucketOf y.key ≠ s.bucketOf x.key := fun eq => no (congrArg _ eq.symm)
      have gapB := near2 differ
      rv_run code' 240
      rw [index]
      rv_run code' 254
      rv_run code' 110
      refine leads_branch (fun start => ?_) fun later => ?_
      · subst start
        rv_run code' 110
        refine leads_pause (known := fun out => Changes [(r 2 - 192#64, 96), (v + 408#64, 8),
          bucketCell s.array (s.bucketOf x.key), bucketCell s.array (s.bucketOf y.key)] heap out ∧
          readLE out (v + 408#64) 8 = y.node ∧
          bucketWord out s.array (s.bucketOf x.key) = 0#64 ∧
          bucketWord out s.array (s.bucketOf y.key) = v + 408#64) ?_ ?_
        · simp only [bucketWord, bucketCell]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> rv_fact
          all_goals simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
        rintro out ⟨changes, link, gone, lead⟩
        refine reached (finish _ out _ changes (by simp [first, differ]) link (by simpa using
          fun _ => lead) (fun _ _ => gone) (by rv_fact) ?_ (by rv_fact) (by rv_fact) (by rv_fact)
          (by rv_fact))
        rv_keeps
      · rv_run code' 110
        refine leads_pause (known := fun out => Changes [(r 2 - 192#64, 96), (a, 8),
          bucketCell s.array (s.bucketOf x.key), bucketCell s.array (s.bucketOf y.key)] heap out ∧
          readLE out a 8 = y.node ∧
          bucketWord out s.array (s.bucketOf x.key) = 0#64 ∧
          bucketWord out s.array (s.bucketOf y.key) = a) ?_ ?_
        · simp only [bucketWord, bucketCell]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> rv_fact
          all_goals simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
        rintro out ⟨changes, link, gone, lead⟩
        refine reached (finish _ out _ changes (by simp [first, differ]) link (by simpa using
          fun _ => lead) (fun _ _ => gone) (by rv_fact) ?_ (by rv_fact) (by rv_fact) (by rv_fact)
          (by rv_fact))
        rv_keeps
  · rv_run code' 110
    rw [ite_eq_right first]
    rv_run code' 110
    rw [ite_eq_right some]
    rv_run code'
    rv_call (leads_keyHash (o := y.key) setting) with q mid after answer
    rv_run code' 88
    rw [rem]
    rv_run code' 104 110
    refine leads_branch (fun same => ?_) fun no => ?_
    · have same := small _ _ ltX ltY same
      rv_run code' 110
      refine leads_pause (known := fun out => Changes [(r 2 - 192#64, 96), (a, 8)] heap out ∧
        readLE out a 8 = y.node) ?_ ?_
      · refine ⟨?_, ?_⟩ <;> rv_fact
      rintro out ⟨changes, link⟩
      refine reached (finish _ out _ changes (by simp) link (by simp [same])
        (fun _ all => absurd same (all y rfl)) (by rv_fact) ?_ (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact))
      rv_keeps
    · have differ : s.bucketOf y.key ≠ s.bucketOf x.key := fun eq => no (congrArg _ eq.symm)
      have gapB := near2 differ
      rv_run code' 98
      rw [index]
      rv_run code' 100
      rw [BitVec.add_comm (BitVec.ofNat 64 (8 * s.bucketOf y.key))]
      rv_run code' 104
      rv_run code' 110
      refine leads_pause (known := fun out => Changes [(r 2 - 192#64, 96), (a, 8),
        bucketCell s.array (s.bucketOf y.key)] heap out ∧ readLE out a 8 = y.node ∧
        bucketWord out s.array (s.bucketOf y.key) = a) ?_ ?_
      · simp only [bucketWord, bucketCell]
        refine ⟨?_, ?_, ?_⟩ <;> rv_fact
        all_goals simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
      rintro out ⟨changes, link, lead⟩
      refine reached (finish _ out _ changes (by simp [differ]) link (by simpa using
        fun _ => lead) (fun yes => absurd yes first) (by rv_fact) ?_ (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact))
      rv_keeps

/-- The function has taken the entry out of the hash table. -/
theorem removeCut (site : RemoveNodeSite p lib H v s xs x ys cell r m) :
    Leads p lib ⟨coreRV64RemoveNodeBase, r, m⟩
      (Reached (coreRV64RemoveNodeBase + 110#64) (RemoveCut p lib H cell v s xs x ys r m)) := by
  refine (removeOpen site).bind fun t hold => ?_
  obtain ⟨at_, now⟩ := hold
  obtain ⟨_, u, heap⟩ := t
  subst at_
  cases ys with
  | nil => exact cut_last site now
  | cons y ys => exact cut_middle site now

end BtcLean.Impl.ISA.RV64.Chain
