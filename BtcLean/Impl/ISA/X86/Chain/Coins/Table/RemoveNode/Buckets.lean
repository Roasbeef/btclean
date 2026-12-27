import BtcLean.Impl.ISA.X86.Chain.Coins.OutPointHash
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.RemoveNode.Cut

/-!
# The writes to the hash table for a removed entry on x86-64

Checked claims:

* `removeCut`: the function has taken the entry out of the hash table.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheShape Entry OutPointAt bucketCell bucketWord
  changes_copy changes_frozen copy_head copy_slice frontOf last_near ofNat_zero part_slice
  shift_three)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {v fs : Word} {s : CacheShape}
  {xs ys : List Entry} {x y : Entry} {r u w : Nat → Word} {m heap out : Memory} {g : Flags}

set_option maxRecDepth 65536 in
/-- The entry is the last one of the list. -/
private theorem cut_last (site : RemoveNodeSite p lib H v s xs x [] fs r m)
    (now : RemoveOpened p lib H fs v s xs x [] r m u heap) :
    Leads p lib ⟨coreAMD64RemoveNodeBase + 64#64, u, g, heap, fs⟩
      (Reached (coreAMD64RemoveNodeBase + 126#64) fs
        (RemoveCut p lib H fs v s xs x [] r m)) := by
  have cache := site.cache
  have zone := site.near
  have lt := CacheShape.bucket_lt cache.some x.key
  have near := last_near (v + 408#64) (xs.map Entry.node)
  have finish := fun S out w => removeCut_of (S := S) (out := out) (w := w) site now
  have setting := now.frame.setting
  obtain ⟨frame, before, u0, u2, u5, u7, u12, u13, u15⟩ := now
  have u3 := frame.u3
  have u14 := frame.u14
  have df := frame.df
  have wide : Changes [(r 4 - 120#64, 128)] m heap :=
    before.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .head (by omega)⟩)
  have next : readLE heap x.node 8 = 0#64 := by
    refine (read_copied (changes_copy wide (List.forall_mem_singleton.mpr
      ((cache.node_off site.mem site.off).mono_right (.head (by omega)))))).trans
        (cache.next site.order).2
  have word : readLE heap (s.array + BitVec.ofNat 64 (8 * s.bucketOf x.key)) 8 =
      bucketWord m s.array (s.bucketOf x.key) :=
    read_copied (changes_copy wide (List.forall_mem_singleton.mpr
      ((cache.array_off site.off).mono_right (RV64.Chain.part_slice (by
        have := CacheShape.bucket_lt cache.some x.key
        omega)))))
  have mem1 : frontOf v xs ∈ (v + 408#64) :: (xs.map Entry.node ++ [x.node]) := by
    simp only [List.mem_cons, List.mem_append] at near ⊢
    tauto
  have memX : x.node ∈ (v + 408#64) :: (xs.map Entry.node ++ [x.node]) := by simp
  have other : frontOf v xs ≠ x.node := fun eq => by
    have once := zone.once
    rw [← List.cons_append, List.nodup_append] at once
    exact once.2.2 _ near _ (.head _) eq
  have gap := zone.two mem1 memX other
  have place : Owned (reads p) (writes p) 8
      (s.array + BitVec.ofNat 64 (8 * s.bucketOf x.key), 8) := zone.place lt
  have ownA : Owned (reads p) (writes p) 8 (frontOf v xs, 8) := zone.own _ mem1
  have ownL : Owned (reads p) (writes p) 8 (v + 408#64, 8) := zone.own _ (.head _)
  have ownX : Owned (reads p) (writes p) 8 (x.node, 8) := zone.own _ memX
  have offA := zone.away mem1 lt
  have offX := zone.away memX lt
  have offL := zone.away (.head _) lt
  have offLX := zone.two (.head _) memX fun eq => (List.nodup_cons.mp zone.once).1 (by simp [eq])
  clear before wide zone
  generalize frontOf v xs = a at *
  simp only [List.map_nil, List.headD_nil] at *
  have code' := setting.code .removeNode
  by_cases first : bucketWord m s.array (s.bucketOf x.key) = a
  · have both : ∀ out w, Changes [(a, 8), bucketCell s.array (s.bucketOf x.key)] heap out →
        readLE out a 8 = 0#64 → bucketWord out s.array (s.bucketOf x.key) = 0#64 →
        Keeps [3, 4, 14] w u → Forward w → w 5 = 0#64 →
        RemoveCut p lib H fs v s xs x [] r m w out := by
      intro out w changes link gone kept df w5
      refine finish _ out w changes ?off link (by simp) (fun _ _ => gone) kept df w5
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro q (rfl | rfl)
      · exact .inl rfl
      · exact .inr (.inr (.inl ⟨rfl, first, by simp⟩))
    rw [first] at word
    x_run code' 122 240
    x_run code' 332 352
    x_run code' 332 352
    refine leads_branch (fun start => ?_) fun later => ?_
    · subst start
      x_run code' 126
      refine leads_pause (known := fun out =>
        Changes [(v + 408#64, 8), bucketCell s.array (s.bucketOf x.key)] heap out ∧
          readLE out (v + 408#64) 8 = 0#64 ∧ bucketWord out s.array (s.bucketOf x.key) = 0#64)
        ⟨by region, by x_fact, ?gone⟩ ?_
      case gone =>
        unfold bucketWord
        x_fact
        simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
      rintro out ⟨changes, link, gone⟩
      exact reached (both _ _ changes link gone (by x_keeps) df (by simp [put]))
    · x_run code' 126
      refine leads_pause (known := fun out =>
        Changes [(a, 8), bucketCell s.array (s.bucketOf x.key)] heap out ∧
          readLE out a 8 = 0#64 ∧ bucketWord out s.array (s.bucketOf x.key) = 0#64)
        ⟨by region, by x_fact, ?away⟩ ?_
      case away =>
        unfold bucketWord
        x_fact
        simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
      rintro out ⟨changes, link, gone⟩
      exact reached (both _ _ changes link gone (by x_keeps) df (by simp [put]))
  · x_run code' 122 240
    rw [ite_eq_right first]
    x_run code' 122
    x_run code' 126
    refine leads_pause (known := fun out => Changes [(a, 8)] heap out ∧ readLE out a 8 = 0#64)
      ⟨by region, by x_fact⟩ ?_
    rintro out ⟨changes, link⟩
    refine reached (finish _ out _ changes (by simp) link (by simp) (fun no => absurd no first)
      (fun _ _ => rfl) df u5)

set_option maxRecDepth 65536 in
/-- Another entry follows. -/
private theorem cut_middle (site : RemoveNodeSite p lib H v s xs x (y :: ys) fs r m)
    (now : RemoveOpened p lib H fs v s xs x (y :: ys) r m u heap) :
    Leads p lib ⟨coreAMD64RemoveNodeBase + 64#64, u, g, heap, fs⟩
      (Reached (coreAMD64RemoveNodeBase + 126#64) fs
        (RemoveCut p lib H fs v s xs x (y :: ys) r m)) := by
  have cache := site.cache
  have stack := site.stack
  have zone := site.near
  have ltX := CacheShape.bucket_lt cache.some x.key
  have ltY := CacheShape.bucket_lt cache.some y.key
  have near := last_near (v + 408#64) (xs.map Entry.node)
  have finish := fun S out w => removeCut_of (S := S) (out := out) (w := w) site now
  have setting := now.frame.setting
  obtain ⟨frame, before, u0, u2, u5, u7, u12, u13, u15⟩ := now
  have u3 := frame.u3
  have u4 := frame.u4
  have u14 := frame.u14
  have df := frame.df
  have wide : Changes [(r 4 - 120#64, 128)] m heap :=
    before.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .head (by omega)⟩)
  have inside : y ∈ s.entries := by simp [site.order]
  have entry := cache.entries y inside
  have own : Owned (reads p) (writes p) 8 (y.node, 120) := entry.own
  have object : Owned (reads p) (writes p) 8 (v, 456) := cache.object
  have objectOff := site.off _ (.head _)
  have nodeOff := cache.node_off inside site.off
  have next : readLE heap x.node 8 = y.node := by
    refine (read_copied (changes_copy wide (List.forall_mem_singleton.mpr
      ((cache.node_off site.mem site.off).mono_right (.head (by omega)))))).trans
        (cache.next site.order).2
  have key : OutPointAt (user p) (y.node + 8#64) y.key heap :=
    entry.key.copied (changes_copy wide (List.forall_mem_singleton.mpr
      (nodeOff.mono_right (part_slice (o := 8) (by omega)))))
  have table : Copy m heap (v + 368#64) (v + 368#64) 40 :=
    changes_copy wide (List.forall_mem_singleton.mpr
      (objectOff.mono_right (part_slice (o := 368) (by omega))))
  have k0 : readLE heap (v + 368#64) 8 = s.k0 :=
    (read_copied (copy_head table (by omega))).trans cache.k0
  have k1 : readLE heap (v + 376#64) 8 = s.k1 := by
    have := read_copied (copy_slice table (o := 8) (k := 8) (by omega))
    rw [BitVec.add_assoc] at this
    exact this.trans cache.k1
  have array : readLE heap (v + 392#64) 8 = s.array := by
    have := read_copied (copy_slice table (o := 24) (k := 8) (by omega))
    rw [BitVec.add_assoc] at this
    exact this.trans cache.array
  have count : readLE heap (v + 400#64) 8 = BitVec.ofNat 64 s.count := by
    have := read_copied (copy_slice table (o := 32) (k := 8) (by omega))
    rw [BitVec.add_assoc] at this
    exact this.trans cache.count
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
  have some : y.node ≠ 0#64 := zone.live _ (by simp)
  have gap := zone.two memA memX other
  have placeX : Owned (reads p) (writes p) 8
      (s.array + BitVec.ofNat 64 (8 * s.bucketOf x.key), 8) := zone.place ltX
  have placeY : Owned (reads p) (writes p) 8
      (s.array + BitVec.ofNat 64 (8 * s.bucketOf y.key), 8) := zone.place ltY
  have ownA : Owned (reads p) (writes p) 8 (frontOf v xs, 8) := zone.own _ memA
  have ownL : Owned (reads p) (writes p) 8 (v + 408#64, 8) := zone.own _ (.head _)
  have ownX : Owned (reads p) (writes p) 8 (x.node, 8) := zone.own _ memX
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
  have offB (o : OutPoint) : Apart (r 4 - 120#64, 128) (bucketCell s.array (s.bucketOf o)) :=
    (cache.array_off site.off).mono_right (part_slice (by
      have := CacheShape.bucket_lt cache.some o
      omega))
  have offBX := offB x.key
  have offBY := offB y.key
  have offS := (cache.node_off site.mem site.off).mono_right (Part.head (n := 120) (k := 8)
    (by omega))
  have word : readLE heap (s.array + BitVec.ofNat 64 (8 * s.bucketOf x.key)) 8 =
      bucketWord m s.array (s.bucketOf x.key) :=
    read_copied (changes_copy wide (List.forall_mem_singleton.mpr offBX))
  have rem : RV64.Chain.outPointHash s.k0 s.k1 y.key % BitVec.ofNat 64 s.count =
      BitVec.ofNat 64 (s.bucketOf y.key) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, toNat_small (by omega), toNat_small (by omega), CacheShape.bucketOf]
  have index := shift_three (s.bucketOf y.key)
  have small (i j : Nat) (one : i < s.count) (two : j < s.count)
      (eq : BitVec.ofNat 64 i = BitVec.ofNat 64 j) : j = i := by
    have := congrArg BitVec.toNat eq
    rwa [toNat_small (by omega), toNat_small (by omega), eq_comm] at this
  have host := setting.host
  have guard := host.guard
  have guardFixed := host.guardFixed
  clear wide zone table
  generalize frontOf v xs = a at *
  simp only [List.map_cons, List.headD_cons] at *
  have code' := setting.code .removeNode
  have linked := setting.code
  by_cases first : bucketWord m s.array (s.bucketOf x.key) = a
  · rw [first] at word
    x_run code' 122 240
    rw [ite_eq_left first]
    x_run code' 122 320
    rw [ite_eq_right some]
    x_run code' 122
    have push : Changes [(r 4 - 96#64, 24)] heap
        (storeLE 8 (storeLE 8 heap (r 4 + 18446744073709551536#64) (readLE m (v + 400#64) 8))
          (r 4 + 18446744073709551520#64) 6956289#64) := by region
    have key1 := key.copied (p := user p) (changes_copy push (List.forall_mem_singleton.mpr
      ((nodeOff.mono (show Part (r 4 - 96#64, 24) (r 4 - 120#64, 128) by region)).mono_right
        (show Part (y.node + 8#64, 36) (y.node, 120) by region))))
    refine leads_after (leads_outPointHash (o := y.key) host linked
      ⟨?link, ?df, ?stack, ?top, ?txid, ?bytes, ?vout, ?apart⟩) host.keep
      fun q g1 out top1 kept df1 changes1 answer same1 => ?back
    case link => x_side
    case df => x_fact
    case stack => simp only [↓readPut, subLiteral]; region
    case top => simp only [↓readPut]; region
    case txid => have := key1.shown; simp only [↓readPut]; region
    case bytes => simp only [↓readPut]; exact key1.txid
    case vout =>
      have wide_ := entry.key.vout
      rw [BitVec.add_assoc] at wide_
      simp only [↓readPut]
      rw [show y.node + 40#64 = y.node + (8#64 + 32#64) from rfl, wide_]
      exact narrow_wide _
    case apart =>
      have gap_ := (nodeOff.mono (show Part (r 4 - 120#64, 24) (r 4 - 120#64, 128) by
        region)).mono_right (show Part (y.node + 8#64, 32) (y.node, 120) by region)
      simp only [↓readPut, subLiteral]
      region
    try simp only [↓readPut, addLiterals, subLiteral, BitVec.add_assoc] at top1 changes1 answer
    simp only [↓readPut, readMemory]
    rw [cache.k0, cache.k1] at answer
    rw [show r 4 + 18446744073709551496#64 = r 4 - 120#64 by bv_omega] at changes1
    have total : Changes [(r 4 - 120#64, 48)] heap out :=
      (push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)).trans
        (changes1.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .head (by omega)⟩))
    have spill : readLE out (r 4 + 18446744073709551536#64) 8 = BitVec.ofNat 64 s.count :=
      (read_copied (changes_copy changes1 (List.forall_mem_singleton.mpr (by region)))).trans
        (by rw [cache.count]; x_fact)
    have code'' := (linked.frozen same1) .removeNode
    have q3 : q 3 = x.node := (kept 3 (by decide)).trans (by simp only [↓readPut]; try exact u3)
    have q4 : q 4 = r 4 - 88#64 := by rw [top1]; bv_omega
    have q5 : q 5 = y.node := (kept 5 (by decide)).trans (by simp only [↓readPut]; try exact u5)
    have q12 : q 12 = a := (kept 12 (by decide)).trans (by simp only [↓readPut]; try exact u12)
    have q13 : q 13 = BitVec.ofNat 64 (8 * s.bucketOf x.key) :=
      (kept 13 (by decide)).trans (by simp only [↓readPut]; try exact u13)
    have q14 : q 14 = v + 368#64 := (kept 14 (by decide)).trans
      (by simp only [↓readPut]; try exact u14)
    have q15 : q 15 = BitVec.ofNat 64 (s.bucketOf x.key) :=
      (kept 15 (by decide)).trans (by simp only [↓readPut]; try exact u15)
    have later {o n : Word} {k : Nat} (read : readLE heap o k = n)
        (apart : Apart (r 4 - 120#64, 48) (o, k)) : readLE out o k = n :=
      (read_copied (changes_copy total (List.forall_mem_singleton.mpr apart))).trans read
    have low : Part (r 4 - 120#64, 48) (r 4 - 120#64, 128) := .head (by omega)
    have xOut : readLE out x.node 8 = y.node := later next
      ((offS.mono low).mono_right .refl)
    have arrayOut : readLE out (v + 392#64) 8 = s.array := later array
      ((objectOff.mono low).mono_right (part_slice (o := 392) (by omega)))
    have wordOut : readLE out (s.array + BitVec.ofNat 64 (8 * s.bucketOf x.key)) 8 = a :=
      later word (offBX.mono low)
    have nextM : readLE m x.node 8 = y.node := (cache.next site.order).2
    have nonzeroM : ¬readLE m (v + 400#64) 8 = 0#64 := fun zero =>
      absurd (ofNat_zero (by omega) (cache.count.symm.trans zero)) (by have := cache.some; omega)
    have keeps : Keeps [3, 4, 14] q u := fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · rw [q3, u3]
      · rw [q4, u4]
      · rw [q14, u14]
    have through : ∀ w, Keeps [3, 4, 14] w q → Keeps [3, 4, 14] w u :=
      fun w same i hi => (same i hi).trans (keeps i hi)
    x_run code'' 122 297
    rw [ite_eq_right some]
    x_run code'' 122 297
    rw [cache.count, rem]
    refine leads_branch (fun same_ => ?_) fun no => ?_
    · have same := small _ _ ltX ltY same_
      x_run code'' 126
      refine leads_pause (known := fun after => Changes [(a, 8)] out after ∧
        readLE after a 8 = y.node) ⟨by region, by x_fact⟩ ?_
      rintro after ⟨changes, link⟩
      have both : Changes [(r 4 - 120#64, 48), (a, 8)] heap after :=
        (total.mono (by simp)).trans (changes.mono (by simp))
      refine reached (finish _ after _ both ?off link (by simp [same])
        (fun _ all => absurd same (all y rfl)) (through _ (by x_keeps))
        (by x_fact) (by simp [put]))
      case off =>
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro c (rfl | rfl)
        · exact .inr (.inl rfl)
        · exact .inl rfl
    · have differ : s.bucketOf y.key ≠ s.bucketOf x.key := fun eq => no (congrArg _ eq.symm)
      have gapB := near2 differ
      have placeM : Owned (reads p) (writes p) 8
          (readLE m (v + 392#64) 8 + BitVec.ofNat 64 (8 * s.bucketOf x.key), 8) := by
        rw [cache.array]
        exact placeX
      x_run code'' 122 323
      rw [cache.array, wordOut, ite_eq_right some]
      x_run code'' 122 323
      x_run code'' 122 352
      have done : ∀ w after, Changes [(a, 8), bucketCell s.array (s.bucketOf x.key),
            bucketCell s.array (s.bucketOf y.key)] out after → readLE after a 8 = y.node →
          bucketWord after s.array (s.bucketOf x.key) = 0#64 →
          bucketWord after s.array (s.bucketOf y.key) = a →
          Keeps [3, 4, 14] w q → Forward w → w 5 = y.node →
          RemoveCut p lib H fs v s xs x (y :: ys) r m w after := by
        intro w after changes link gone lead same df w5
        have all : Changes [(r 4 - 120#64, 48), (a, 8), bucketCell s.array (s.bucketOf x.key),
              bucketCell s.array (s.bucketOf y.key)] heap after :=
          (total.mono (by simp)).trans (changes.mono (by simp))
        refine finish _ after w all ?off link (by simpa using fun _ => lead) (fun _ _ => gone)
          (through w same) df w5
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro c (rfl | rfl | rfl | rfl)
        · exact .inr (.inl rfl)
        · exact .inl rfl
        · exact .inr (.inr (.inl ⟨rfl, first, by simpa using differ⟩))
        · exact .inr (.inr (.inr ⟨y, rfl, differ, rfl⟩))
      refine leads_branch (fun start => ?_) fun later_ => ?_
      · subst start
        x_run code'' 126
        refine leads_pause (known := fun after => Changes [(v + 408#64, 8),
            bucketCell s.array (s.bucketOf x.key), bucketCell s.array (s.bucketOf y.key)]
              out after ∧ readLE after (v + 408#64) 8 = y.node ∧
            bucketWord after s.array (s.bucketOf x.key) = 0#64 ∧
            bucketWord after s.array (s.bucketOf y.key) = v + 408#64)
          ?known ?_
        case known =>
          unfold bucketWord
          refine ⟨by region, by x_fact, ?_, ?_⟩ <;> x_fact
          all_goals simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
        rintro after ⟨changes, link, gone, lead⟩
        exact reached (done _ after changes link gone lead (by x_keeps) (by x_fact) (by simp [put]))
      · x_run code'' 126
        refine leads_pause (known := fun after => Changes [(a, 8),
            bucketCell s.array (s.bucketOf x.key), bucketCell s.array (s.bucketOf y.key)]
              out after ∧ readLE after a 8 = y.node ∧
            bucketWord after s.array (s.bucketOf x.key) = 0#64 ∧
            bucketWord after s.array (s.bucketOf y.key) = a)
          ?known ?_
        case known =>
          unfold bucketWord
          refine ⟨by region, by x_fact, ?_, ?_⟩ <;> x_fact
          all_goals simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
        rintro after ⟨changes, link, gone, lead⟩
        exact reached (done _ after changes link gone lead (by x_keeps) (by x_fact) (by simp [put]))
  · x_run code' 122 240
    rw [ite_eq_right first]
    x_run code' 122
    rw [ite_eq_right some]
    x_run code' 122
    have push : Changes [(r 4 - 96#64, 8)] heap
        (storeLE 8 heap (r 4 + 18446744073709551520#64) 6956117#64) := by region
    have key1 := key.copied (p := user p) (changes_copy push (List.forall_mem_singleton.mpr
      ((nodeOff.mono (show Part (r 4 - 96#64, 8) (r 4 - 120#64, 128) by region)).mono_right
        (show Part (y.node + 8#64, 36) (y.node, 120) by region))))
    refine leads_after (leads_outPointHash (o := y.key) host linked
      ⟨?link2, ?df2, ?stack2, ?top2, ?txid2, ?bytes2, ?vout2, ?apart2⟩) host.keep
      fun q g1 out top1 kept df1 changes1 answer same1 => ?back2
    case link2 => x_side
    case df2 => x_fact
    case stack2 => simp only [↓readPut, subLiteral]; region
    case top2 => simp only [↓readPut]; region
    case txid2 => have := key1.shown; simp only [↓readPut]; region
    case bytes2 => simp only [↓readPut]; exact key1.txid
    case vout2 =>
      have wide_ := entry.key.vout
      rw [BitVec.add_assoc] at wide_
      simp only [↓readPut]
      rw [show y.node + 40#64 = y.node + (8#64 + 32#64) from rfl, wide_]
      exact narrow_wide _
    case apart2 =>
      have gap_ := (nodeOff.mono (show Part (r 4 - 120#64, 24) (r 4 - 120#64, 128) by
        region)).mono_right (show Part (y.node + 8#64, 32) (y.node, 120) by region)
      simp only [↓readPut, subLiteral]
      region
    try simp only [↓readPut, addLiterals, subLiteral, BitVec.add_assoc] at top1 changes1 answer
    simp only [↓readPut, readMemory]
    rw [cache.k0, cache.k1] at answer
    rw [show r 4 + 18446744073709551496#64 = r 4 - 120#64 by bv_omega] at changes1
    have total : Changes [(r 4 - 120#64, 48)] heap out :=
      (push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)).trans
        (changes1.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .head (by omega)⟩))
    have code'' := (linked.frozen same1) .removeNode
    have q3 : q 3 = x.node := (kept 3 (by decide)).trans (by simp only [↓readPut]; try exact u3)
    have q4 : q 4 = r 4 - 88#64 := by rw [top1]; bv_omega
    have q5 : q 5 = y.node := (kept 5 (by decide)).trans (by simp only [↓readPut]; try exact u5)
    have q12 : q 12 = a := (kept 12 (by decide)).trans (by simp only [↓readPut]; try exact u12)
    have q13 : q 13 = BitVec.ofNat 64 s.count :=
      (kept 13 (by decide)).trans (by simp only [↓readPut]; try exact cache.count)
    have q14 : q 14 = v + 368#64 := (kept 14 (by decide)).trans
      (by simp only [↓readPut]; try exact u14)
    have q15 : q 15 = BitVec.ofNat 64 (s.bucketOf x.key) :=
      (kept 15 (by decide)).trans (by simp only [↓readPut]; try exact u15)
    have later {o n : Word} {k : Nat} (read : readLE heap o k = n)
        (apart : Apart (r 4 - 120#64, 48) (o, k)) : readLE out o k = n :=
      (read_copied (changes_copy total (List.forall_mem_singleton.mpr apart))).trans read
    have low : Part (r 4 - 120#64, 48) (r 4 - 120#64, 128) := .head (by omega)
    have xOut : readLE out x.node 8 = y.node := later next
      ((offS.mono low).mono_right .refl)
    have arrayOut : readLE out (v + 392#64) 8 = s.array := later array
      ((objectOff.mono low).mono_right (part_slice (o := 392) (by omega)))
    have nextM : readLE m x.node 8 = y.node := (cache.next site.order).2
    have nonzeroM : ¬readLE m (v + 400#64) 8 = 0#64 := fun zero =>
      absurd (ofNat_zero (by omega) (cache.count.symm.trans zero)) (by have := cache.some; omega)
    have keeps : Keeps [3, 4, 14] q u := fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · rw [q3, u3]
      · rw [q4, u4]
      · rw [q14, u14]
    have through : ∀ w, Keeps [3, 4, 14] w q → Keeps [3, 4, 14] w u :=
      fun w same i hi => (same i hi).trans (keeps i hi)
    x_run code'' 122 119
    rw [cache.count, rem]
    refine leads_branch (fun same_ => ?_) fun no => ?_
    · have same := small _ _ ltX ltY same_
      x_run code'' 126
      refine leads_pause (known := fun after => Changes [(a, 8)] out after ∧
        readLE after a 8 = y.node) ⟨by region, by x_fact⟩ ?_
      rintro after ⟨changes, link⟩
      have both : Changes [(r 4 - 120#64, 48), (a, 8)] heap after :=
        (total.mono (by simp)).trans (changes.mono (by simp))
      refine reached (finish _ after _ both ?off2 link (by simp [same])
        (fun yes => absurd yes first) (through _ (by x_keeps)) (by x_fact) (by simp [put]))
      case off2 =>
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro c (rfl | rfl)
        · exact .inr (.inl rfl)
        · exact .inl rfl
    · have differ : s.bucketOf y.key ≠ s.bucketOf x.key := fun eq => no (congrArg _ eq.symm)
      have gapB := near2 differ
      have placeN : Owned (reads p) (writes p) 8
          (readLE m (v + 392#64) 8 + BitVec.ofNat 64 (s.bucketOf y.key) <<< 3, 8) := by
        rw [cache.array, index]
        exact placeY
      x_run code'' 119
      rw [cache.array, index] at code'' ⊢
      x_run code'' 126
      refine leads_pause (known := fun after => Changes [(a, 8),
          bucketCell s.array (s.bucketOf y.key)] out after ∧ readLE after a 8 = y.node ∧
          bucketWord after s.array (s.bucketOf y.key) = a) ?known ?_
      case known =>
        unfold bucketWord
        refine ⟨by region, by x_fact, ?_⟩
        x_fact
        all_goals simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
      rintro after ⟨changes, link, lead⟩
      have both : Changes [(r 4 - 120#64, 48), (a, 8), bucketCell s.array (s.bucketOf y.key)]
          heap after := (total.mono (by simp)).trans (changes.mono (by simp))
      refine reached (finish _ after _ both ?off3 link (by simpa using fun _ => lead)
        (fun yes => absurd yes first) (through _ (by x_keeps)) (by x_fact) (by simp [put]))
      case off3 =>
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro c (rfl | rfl | rfl)
        · exact .inr (.inl rfl)
        · exact .inl rfl
        · exact .inr (.inr (.inr ⟨y, rfl, differ, rfl⟩))

/-- The function has taken the entry out of the hash table. -/
theorem removeCut (site : RemoveNodeSite p lib H v s xs x ys fs r m) :
    Leads p lib ⟨coreAMD64RemoveNodeBase, r, g, m, fs⟩
      (Reached (coreAMD64RemoveNodeBase + 126#64) fs (RemoveCut p lib H fs v s xs x ys r m)) := by
  refine (removeOpen site).bind fun t hold => ?_
  obtain ⟨at_, tls, now⟩ := hold
  obtain ⟨_, u, g, heap, seg⟩ := t
  subst at_
  subst tls
  cases ys with
  | nil => exact cut_last site now
  | cons y ys => exact cut_middle site now

end BtcLean.Impl.ISA.X86.Chain
