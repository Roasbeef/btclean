import BtcLean.Impl.ISA.RV64.Chain.HeaderRehash
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.AddFrame
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.AddSite
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.Added
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.Linking

/-!
  # The insertion into the table of all headers in Core on RV64

  Checked claims:
  * `leads_headerInsert`: the table then also has the new node.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {h b c x cell : Word} {n n' : Nat}
  {ks ks' : List Word} {name : Word → Hash256} {m heap : Memory} {r u v : Nat → Word}

set_option maxRecDepth 65536 in
/-- The question whether the table grows. -/
private theorem insert_ask (site : AddSite p lib H h b n ks name x cell r m) :
    Leads p lib ⟨coreRV64HeaderInsertBase, r, m⟩ (Reached (coreRV64HeaderInsertBase + 60#64)
      fun u heap => AddFrame p lib cell r heap ∧ Frozen p m heap ∧
        Changes [(r 2 - 4240#64, 4240), (h + 40#64, 8)] m heap ∧
        (u 10 &&& 255#64 = 0#64 ∨ u 10 &&& 255#64 ≠ 0#64 ∧ ∃ n', 2 ≤ n' ∧
          n' ≤ 4 * ks.length + 32 ∧ u 11 = BitVec.ofNat 64 n') ∧ u 2 = r 2 - 80#64 ∧ u 8 = h ∧
        u 9 = BitVec.ofNat 64 (bucketOf n (name x)) ∧ u 18 = x ∧ u 19 = hashCode (name x) ∧
        u 20 = cell ∧ Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r) := by
  obtain ⟨host, code, heaps, bytes, growth, link, stack, stackTaken, table, more, gap, own, live,
    nodeStack, nodeGap, key, fresh, r10, r11, r12, r13, r14, room⟩ := site
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _, null⟩ := host
  have code' := code .headerInsert
  have object := table.object
  have count := table.count
  have size := table.size
  have factor := table.factor
  have objectGap : Apart (r 2 - 4240#64, 4240) (h, 56) := gap _ (.head _)
  have later : Later p m m := .refl
  have few := table.few
  have small := table.small
  rv_run code' 60
  rv_call (leads_growth (n := n) (k := ks.length) growth
    (factor := Eq.trans (b := readLE m (h + 32#64) 4) (by rv_fact) factor)
    (small := by omega)) with q heap changes answer
  refine reached ⟨?_, by assumption, by region, answer, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> rv_fact
  all_goals rv_fact

/-- What the function may change apart from a returned array. -/
abbrev addRanges (h b : Word) (n : Nat) (ks : List Word) (x : Word) (r : Nat → Word) :
    List (Word × Nat) :=
  (r 2 - 4240#64, 4240) :: (h, 48) :: (b, 8 * n) :: (x, 8) :: (x + 192#64, 8) ::
    ks.map fun y => (y, 8)

/-- The table is ready for the new node, maybe with a larger array. -/
private def Ready (p : Permissions) (lib : Library) (H : Heap (Data p)) (h b : Word) (n : Nat)
    (ks : List Word) (name : Word → Hash256) (x cell : Word) (r : Nat → Word) (m : Memory)
    (t : State) : Prop :=
  ∃ c n' ks' gone, ks'.Perm ks ∧ Linking p lib H h c n' ks' name x cell r t.regs t.mem ∧
    t.pc = (if bucketWord t.mem c (bucketOf n' (name x)) = 0#64
      then coreRV64HeaderInsertBase + 164#64 else coreRV64HeaderInsertBase + 86#64) ∧
    (gone = [] ∨ gone = oldArray h b n) ∧ Frozen p m t.mem ∧
    Since H gone (addRanges h b n ks x r) (units (8 * (4 * ks.length + 32))) m t.mem ∧
    (c = b ∧ n' = n ∨ Unused H m (c, 8 * n'))

set_option maxRecDepth 65536 in
/-- The table does not grow. -/
private theorem insert_same (site : AddSite p lib H h b n ks name x cell r m)
    (frame : AddFrame p lib cell r heap) (same : Frozen p m heap)
    (changes : Changes [(r 2 - 4240#64, 4240), (h + 40#64, 8)] m heap)
    (no : u 10 &&& 255#64 = 0#64) (u2 : u 2 = r 2 - 80#64) (u8 : u 8 = h)
    (u9 : u 9 = BitVec.ofNat 64 (bucketOf n (name x))) (u18 : u 18 = x)
    (u19 : u 19 = hashCode (name x)) (u20 : u 20 = cell)
    (kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r) :
    Leads p lib ⟨coreRV64HeaderInsertBase + 60#64, u, heap⟩
      (Ready p lib H h b n ks name x cell r m) := by
  obtain ⟨_, _, heaps, bytes, growth, link, stack, stackTaken, table, more, gap, own, live,
    nodeStack, nodeGap, key, fresh, r10, r11, r12, r13, r14, room⟩ := site
  have ⟨host, code, s1, s8, s9, s18, s19, s20, sg⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _, null⟩ := host
  have code' := code .headerInsert
  have object := table.object
  have objectGap : Apart (r 2 - 4240#64, 4240) (h, 56) := gap _ (.head _)
  have nodeObject : Apart (x, 200) (h, 56) := nodeGap _ (.head _)
  have start := table.start
  have index := shift_three (bucketOf n (name x))
  have few := table.few
  have some := table.some
  have lt : bucketOf n (name x) < n := Nat.mod_lt _ some
  have place : Owned p.readable p.writable 8 (b + BitVec.ofNat 64 (8 * bucketOf n (name x)), 8) :=
    ⟨shown_word table.array.toShown lt, table.array.write.field _ 8 (by omega)⟩
  rv_run code' 82
  refine leads_branch (fun _ => ?_) fun yes => absurd no yes
  rv_run code' 82
  rw [index, BitVec.add_comm (BitVec.ofNat 64 _) b]
  refine leads_pause (known := fun mid => Changes [(r 2 - 80#64, 24), (x + 192#64, 8)] heap mid ∧
    readLE mid (x + 192#64) 8 = hashCode (name x)) ⟨by region, by rv_fact⟩ ?_
  rintro mid ⟨stores, hash⟩
  have same1 := changes_frozen (p := p) stores (by simpa using ⟨by region, by region⟩)
  have still : Copy heap mid (r 2 - 56#64) (r 2 - 56#64) 56 :=
    changes_copy stores (by simpa using ⟨by region, by region⟩)
  have frame := frame.copied same1 still
  have code' := frame.code .headerInsert
  have total : Changes [(r 2 - 4240#64, 4240), (h + 40#64, 8), (x + 192#64, 8)] m mid :=
    (changes_parts changes (by simpa using ⟨.inl .refl, .inr (.inl .refl)⟩)).trans
      (changes_parts stores (by simpa using ⟨.inl (by region), .inr (.inr .refl)⟩))
  have step : Since H [] _ 0 m mid := .changes total (by
    simpa using ⟨stackTaken, taken_part table.taken (show Part (h + 40#64, 8) (h, 56) by region),
      taken_part (H.inside _ _ _ live) (show Part (x + 192#64, 8) (x, 200) by region)⟩)
  have part : Part (x + 192#64, 8) (x, 200) := by region
  have table' : TableAt p H h b n ks name mid := by
    refine table.stepped step (same.trans same1) null fun q mem => ?_
    rcases (by simpa using mem : _ ∨ _ ∨ _) with rfl | rfl | rfl
    · exact .inr fun q mem => gap q (List.mem_cons_of_mem _ mem)
    · exact .inl .refl
    · exact .inr fun q mem => (nodeGap q (List.mem_cons_of_mem _ mem)).mono part
  have text : Copy m mid (x + 8#64) (x + 8#64) 32 :=
    changes_copy total (by simpa using ⟨by region, by region, by region⟩)
  rv_run code' 164 86
  refine .done ⟨b, n, ks, [], .refl _, ?_, rfl, .inl rfl, same.trans same1, ?_, .inl ⟨rfl, rfl⟩⟩
  · exact
      { frame := frame
        table := table'
        gap := gap
        live := step.blocks _ _ (by decide) (host.live (by region)) live (by simp)
        nodeGap := nodeGap
        key := fun i lt => (text i ((name x).length_val ▸ lt)).trans (key i lt)
        code := hash
        u2 := by rv_fact
        u8 := by rv_fact
        u11 := by rv_fact
        u14 := by rv_fact
        u15 := by rv_fact
        u18 := by rv_fact
        u20 := by rv_fact
        kept := by
          dsimp only
          rv_keeps }
  · refine (step.parts fun q mem => ?_).less (by omega)
    rcases (by simpa using mem : _ ∨ _ ∨ _) with rfl | rfl | rfl
    · exact ⟨_, .head _, .refl⟩
    · exact ⟨(h, 48), by simp, by region⟩
    · exact ⟨(x + 192#64, 8), by simp, .refl⟩

set_option maxRecDepth 65536 in
/-- The table grows. -/
private theorem insert_grow (site : AddSite p lib H h b n ks name x cell r m)
    (frame : AddFrame p lib cell r heap) (same : Frozen p m heap)
    (changes : Changes [(r 2 - 4240#64, 4240), (h + 40#64, 8)] m heap)
    (yes : u 10 &&& 255#64 ≠ 0#64) (many : 2 ≤ n') (dense : n' ≤ 4 * ks.length + 32)
    (u11 : u 11 = BitVec.ofNat 64 n') (u2 : u 2 = r 2 - 80#64) (u8 : u 8 = h) (u18 : u 18 = x)
    (u19 : u 19 = hashCode (name x)) (u20 : u 20 = cell)
    (kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r) :
    Leads p lib ⟨coreRV64HeaderInsertBase + 60#64, u, heap⟩
      (Ready p lib H h b n ks name x cell r m) := by
  obtain ⟨_, _, heaps, bytes, growth, link, stack, stackTaken, table, more, gap, own, live,
    nodeStack, nodeGap, key, fresh, r10, r11, r12, r13, r14, room⟩ := site
  have ⟨host, code, s1, s8, s9, s18, s19, s20, sg⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _, null⟩ := host
  have code' := code .headerInsert
  have object := table.object
  have objectGap : Apart (r 2 - 4240#64, 4240) (h, 56) := gap _ (.head _)
  have nodeObject : Apart (x, 200) (h, 56) := nodeGap _ (.head _)
  rv_run code' 138
  refine leads_branch (fun no => absurd no yes) fun _ => ?_
  rv_run code' 138
  refine leads_pause (known := fun mid => Changes [(r 2 - 80#64, 24)] heap mid) (by region) ?_
  intro mid stores
  have same1 := changes_frozen (p := p) stores (by simpa using by region)
  have still : Copy heap mid (r 2 - 56#64) (r 2 - 56#64) 56 :=
    changes_copy stores (by simpa using by region)
  have frame := frame.copied same1 still
  have code' := frame.code .headerInsert
  have total : Changes [(r 2 - 4240#64, 4240), (h + 40#64, 8)] m mid :=
    changes.trans (changes_parts stores (by simpa using .inl (by region)))
  have step : Since H [] _ 0 m mid := .changes total (by
    simpa using ⟨stackTaken, taken_part table.taken (show Part (h + 40#64, 8) (h, 56) by region)⟩)
  have table' : TableAt p H h b n ks name mid := by
    refine table.stepped step (same.trans same1) null fun q mem => ?_
    rcases (by simpa using mem : _ ∨ _) with rfl | rfl
    · exact .inr fun q mem => gap q (List.mem_cons_of_mem _ mem)
    · exact .inl .refl
  have low : Part (r 2 - 4240#64, 4160) (r 2 - 4240#64, 4240) := .head (by decide)
  have deep : r 2 + 18446744073709551536#64 - 4160#64 = r 2 - 4240#64 := by bv_omega
  have deep' : r 2 - 80#64 - 4160#64 = r 2 - 4240#64 := by rw [BitVec.sub_sub]; rfl
  have cheap : units (8 * n') ≤ units (8 * (4 * ks.length + 32)) := by
    unfold units
    omega
  have room' : ∃ k, H.room mid (k + units (8 * n')) := by
    obtain ⟨k, all⟩ := step.left (d := units (8 * (4 * ks.length + 32))) (by simpa using room)
    refine ⟨k, room_fewer (n := units (8 * (4 * ks.length + 32)) - units (8 * n')) ?_⟩
    rwa [Nat.add_assoc, Nat.add_sub_cancel' cheap]
  have host := frame.host
  have code := frame.code
  rv_run code' 138
  rv_heap (leads_headerRehash (h := h) (b := b) (n := n) (n' := n') (ks := ks) (name := name)
    (cell := cell) (site := by
      refine ⟨host, code, heaps, bytes, ?_, ?_, ?_, table', fun q mem => ?_, ?_, ?_, many, dense,
        room'⟩
      · simp only [↓readPut]
        decide
      · simp only [↓readPut]
        region
      · simp only [↓readPut]
        rw [deep']
        exact step.owned (taken_part stackTaken low)
      · simp only [↓readPut]
        rw [deep']
        exact (gap q (List.mem_cons_of_mem _ mem)).mono low
      · rv_side
      · rv_side)) with q out same2 keeps answer
  obtain ⟨c, ks', perm, table2, fresh, since⟩ := answer
  simp only [rehashRanges, ↓readPut, deep'] at since
  have frame' := frame
  have nodeOwned : H.Owned mid x 200 := step.owned (H.inside _ _ _ live)
  have clear {a : Word} {k : Nat} (own : H.Owned mid a k)
      (one : Apart (r 2 - 4240#64, 4160) (a, k)) (two : Apart (a, k) (h, 48))
      (three : Apart (a, k) (b, 8 * n)) (four : ∀ y ∈ ks, Apart (a, k) (y, 200)) :
      Copy mid out a a k := by
    refine keeps_copy since.keeps own fun q mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · exact (old_apart table mem).1 ▸ three.symm
    · simp only [List.mem_cons, List.mem_map] at mem
      rcases mem with rfl | rfl | ⟨y, within, rfl⟩
      · exact one
      · exact (two.mono_right (by region)).symm
      · exact ((four y within).mono_right (by region)).symm
  have stay : Copy mid out (r 2 - 56#64) (r 2 - 56#64) 56 := by
    have top : Part (r 2 - 56#64, 56) (r 2 - 4240#64, 4240) := by region
    exact clear (step.owned (taken_part stackTaken top)) (by region) (by region)
      ((gap (b, 8 * n) (by simp [tableParts])).mono top)
      fun y mem => (gap (y, 200) (by simp [tableParts, mem])).mono top
  have node : Copy mid out x x 200 :=
    clear nodeOwned (nodeStack.mono low) (nodeObject.mono_right (by region))
      (nodeGap (b, 8 * n) (by simp [tableParts]))
      fun y mem => nodeGap (y, 200) (by simp [tableParts, mem])
  have frame := frame'.copied same2 stay
  have ⟨host, code, s1, s8, s9, s18, s19, s20, sg⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _, null⟩ := host
  have code' := code .headerInsert
  have start := table2.start
  have count := table2.count
  have index := shift_three (bucketOf n' (name x))
  have few := table2.few
  have some := table2.some
  have lt : bucketOf n' (name x) < n' := Nat.mod_lt _ some
  have place : Owned p.readable p.writable 8 (c + BitVec.ofNat 64 (8 * bucketOf n' (name x)), 8) :=
    ⟨shown_word table2.array.toShown lt, table2.array.write.field _ 8 (by omega)⟩
  rv_run code' 154
  rw [bucket_word some few]
  rv_run code' 160
  rw [index, BitVec.add_comm (BitVec.ofNat 64 _) c]
  refine leads_pause (known := fun fin => Changes [(x + 192#64, 8)] out fin ∧
    readLE fin (x + 192#64) 8 = hashCode (name x)) ⟨by region, by rv_fact⟩ ?_
  rintro fin ⟨stores, hash⟩
  have same3 := changes_frozen (p := p) stores (by simpa using by region)
  have fresh' : Unused H m (c, 8 * n') := fresh.since step
  have moved {z : Word × Nat} (old : ∀ q ∈ (h, 56) :: tableParts h b n ks, Apart z q)
      (new : Apart z (c, 8 * n')) : ∀ q ∈ (h, 56) :: tableParts h c n' ks', Apart z q := by
    intro q mem
    simp only [tableParts, List.mem_cons, List.mem_map] at mem
    rcases mem with rfl | rfl | rfl | ⟨y, mem, rfl⟩
    · exact old _ (.head _)
    · exact old _ (by simp [tableParts])
    · exact new
    · exact old _ (by simp [tableParts, perm.mem_iff.mp mem])
  have gap' := moved gap (fresh'.apart stackTaken).symm
  have nodeGap' := moved nodeGap (fresh.apart nodeOwned).symm
  have part : Part (x + 192#64, 8) (x, 200) := by region
  have nodeLive : H.block out x 200 := by
    refine since.blocks _ _ (by decide) (host.live (by region))
      (step.blocks _ _ (by decide) (host.live (by region)) live (by simp)) fun q old eq => ?_
    have := table.some
    exact apart_ne (nodeGap (b, 8 * n) (by simp [tableParts])) (by decide) (by omega)
      (eq.trans (congrArg Prod.fst (old_apart table old).1))
  have last : Since H [] _ 0 out fin := .changes stores (by
    simpa using taken_part (H.inside _ _ _ nodeLive) part)
  have table3 := table2.stepped last same3 null fun q mem => .inr fun s inside => by
    rw [List.mem_singleton.mp mem]
    exact (nodeGap' s (List.mem_cons_of_mem _ inside)).mono part
  have frame := frame.copied same3 (changes_copy stores (by simpa using by region))
  have code' := frame.code .headerInsert
  rv_run code' 164 86
  have wide : Since H [] (addRanges h b n ks x r) 0 m mid := step.parts fun q mem => by
    rcases (by simpa using mem : _ ∨ _) with rfl | rfl
    · exact ⟨_, .head _, .refl⟩
    · exact ⟨(h, 48), by simp, by region⟩
  have full := ((wide.before since fun q mem => by
    simp only [List.mem_cons, List.mem_map] at mem
    rcases mem with rfl | rfl | ⟨y, mem, rfl⟩
    · exact ⟨_, .head _, low⟩
    · exact ⟨(h, 48), by simp, by region⟩
    · exact ⟨(y, 8), by simp [addRanges, mem], .refl⟩).after last fun q mem =>
      .inl ⟨(x + 192#64, 8), by simp, List.mem_singleton.mp mem ▸ .refl⟩).less
        (d := units (8 * (4 * ks.length + 32))) (by omega)
  have text : Copy m fin (x + 8#64) (x + 8#64) 32 := fun i lt => by
    have one := changes_copy total (a := x + 8#64) (n := 32)
      (by simpa using ⟨by region, by region⟩) i lt
    have two := copy_slice (o := 8) node (by decide) i lt
    have three := changes_copy stores (a := x + 8#64) (n := 32) (by simpa using by region) i lt
    exact three.trans (two.trans one)
  refine .done ⟨c, n', ks', _, perm, ?_, rfl, .inr rfl,
    ((same.trans same1).trans same2).trans same3, full, .inr fresh'⟩
  exact
    { frame := frame
      table := table3
      gap := gap'
      live := last.blocks _ _ (by decide) (host.live (by region)) nodeLive (by simp)
      nodeGap := nodeGap'
      key := fun i lt => (text i ((name x).length_val ▸ lt)).trans (key i lt)
      code := hash
      u2 := by rv_fact
      u8 := by rv_fact
      u11 := by rv_fact
      u14 := by rv_fact
      u15 := by rv_fact
      u18 := by rv_fact
      u20 := by rv_fact
      kept := by
        dsimp only
        rv_keeps }

/-- The new node is in the list. The number of nodes is still the old one. -/
private abbrev Joined (h b : Word) (n : Nat) (ks : List Word) (name : Word → Hash256) (x : Word)
    (u : Nat → Word) (heap : Memory) (t : State) : Prop :=
  t.pc = coreRV64HeaderInsertBase + 98#64 ∧ ∃ ks' : List Word, ks'.Perm (x :: ks) ∧
    RowAt t.mem b (h + 16#64) n (fun x => bucketOf n (name x)) ks' ∧
    Changes ((h + 16#64, 8) :: (b, 8 * n) :: (x, 8) :: ks.map fun y => (y, 8)) heap t.mem ∧
    Keeps [2, 3, 4, 8, 18, 20, 21, 22, 23, 24, 25, 26, 27] t.regs u

set_option maxRecDepth 65536 in
/-- The bucket is not empty. -/
private theorem join_used (now : Linking p lib H h b n ks name x cell r u heap)
    (space : LinkSpace p h b n (x :: ks) u)
    (used : bucketWord heap b (bucketOf n (name x)) ≠ 0#64) :
    Leads p lib ⟨coreRV64HeaderInsertBase + 86#64, u, heap⟩ (Joined h b n ks name x u heap) := by
  have code := now.frame.code .headerInsert
  have row := now.table.row
  have u8 := now.u8
  have u11 := now.u11
  have u15 := now.u15
  have u18 := now.u18
  have lt (y : Word) : bucketOf n (name y) < n := Nat.mod_lt _ space.some
  have at_ := row.word_mem used (lt x)
  obtain ⟨a, e⟩ : ∃ a, readLE heap (b + BitVec.ofNat 64 (8 * bucketOf n (name x))) 8 = a :=
    ⟨_, rfl⟩
  simp only [bucketWord] at at_ used u15
  rw [e] at at_ used u15
  have olds (z : Word) (mem : z ∈ (h + 16#64) :: ks) : z ∈ (h + 16#64) :: x :: ks := by
    simp only [List.mem_cons] at mem ⊢
    tauto
  have memA := olds a at_
  have memX : x ∈ (h + 16#64) :: x :: ks := by simp
  have once : ((h + 16#64) :: x :: ks).Nodup := nodup_parts space.apart
  have once' : ((h + 16#64) :: ks).Nodup := (once.sublist (by simp))
  have new : x ∉ (h + 16#64) :: ks := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at once ⊢
    exact ⟨fun eq => once.1.1 eq.symm, once.2.1⟩
  have place1 := space.place (lt x)
  have next := space.own memX
  have front := space.own memA
  have offX := space.away memX (lt x)
  have offA := space.away memA (lt x)
  have offAX := space.apart_links memA memX fun eq => new (eq ▸ at_)
  rv_run code 98
  have words (i : Nat) (lt' : i < n) : bucketWord
      (storeLE 8 (storeLE 8 heap x (readLE heap a 8)) a x) b i = bucketWord heap b i := by
    have gap1 := space.away memX lt'
    have gap2 := space.away memA lt'
    simp only [bucketWord]
    rv_fact
  obtain ⟨ks', perm, row'⟩ := row.into (x := x)
    (heap := storeLE 8 (storeLE 8 heap x (readLE heap a 8)) a x) (fun z _ => lt z) once'
    (by simp only [bucketWord]; rw [e]; exact used) (lt x)
    (by simp only [bucketWord]; rw [e]; rv_fact) (by simp only [bucketWord]; rw [e]; rv_fact)
    (fun z at_ ne => by
      simp only [bucketWord] at ne
      rw [e] at ne
      have gap1 := space.apart_links memX (olds z at_) fun eq => new (eq ▸ at_)
      have gap2 := space.apart_links memA (olds z at_) ne.symm
      rv_fact)
    words
  refine .done ⟨rfl, ks', perm, row', ?_, ?_⟩
  · refine changes_store (changes_store .refl .refl (by simp) _) .refl ?_ _
    rcases List.mem_cons.mp at_ with rfl | mem
    · exact .head _
    · simp [mem]
  · dsimp only
    rv_keeps

set_option maxRecDepth 65536 in
/-- The bucket is empty. -/
private theorem join_empty (now : Linking p lib H h b n ks name x cell r u heap)
    (space : LinkSpace p h b n (x :: ks) u)
    (empty : bucketWord heap b (bucketOf n (name x)) = 0#64) :
    Leads p lib ⟨coreRV64HeaderInsertBase + 164#64, u, heap⟩ (Joined h b n ks name x u heap) := by
  have code := now.frame.code .headerInsert
  have row := now.table.row
  have count := now.table.count
  have u8 := now.u8
  have u11 := now.u11
  have u14 := now.u14
  have u18 := now.u18
  have object := now.table.object
  have lt (y : Word) : bucketOf n (name y) < n := Nat.mod_lt _ space.some
  have memL : h + 16#64 ∈ (h + 16#64) :: x :: ks := .head _
  have memX : x ∈ (h + 16#64) :: x :: ks := by simp
  have once : ((h + 16#64) :: x :: ks).Nodup := nodup_parts space.apart
  have once' : ((h + 16#64) :: ks).Nodup := (once.sublist (by simp))
  have new : x ∉ (h + 16#64) :: ks := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at once ⊢
    exact ⟨fun eq => once.1.1 eq.symm, once.2.1⟩
  have place1 := space.place (lt x)
  have next := space.own memX
  have front := space.own memL
  have offX := space.away memX (lt x)
  have offL := space.away memL (lt x)
  have offLX := space.apart_links memL memX fun eq => new (eq ▸ .head _)
  have offObject : Apart (x, 200) (h, 56) := now.nodeGap _ (.head _)
  have olds (z : Word) (mem : z ∈ (h + 16#64) :: ks) : z ∈ (h + 16#64) :: x :: ks := by
    simp only [List.mem_cons] at mem ⊢
    tauto
  have few := space.few
  have head := row.chain
  cases ks with
  | nil =>
    have head : readLE heap (h + 16#64) 8 = 0#64 := head
    rv_run code 98
    rv_run code 98
    refine .done ⟨rfl, [x], .refl _, ?_, changes_store (changes_store (changes_store .refl .refl
      (by simp) _) .refl (.head _) _) (part_slice (n := 8 * n) (by have := lt x; omega))
      (by simp) _, ?_⟩
    · refine row.front (by simp) (by simp) (by simpa using space.live memL) empty ?_ ?_ (by simp)
        ?_ (by simp) fun i lt' ne _ => ?_
      · rv_fact
      · rv_fact
      · simp only [bucketWord]
        rv_fact
        simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
      · have gap1 := space.between ne lt' (lt x)
        have gap2 := space.away memX lt'
        have gap3 := space.away memL lt'
        simp only [bucketWord]
        rv_fact
    · dsimp only
      rv_keeps
  | cons y ys =>
    have head : readLE heap (h + 16#64) 8 = y := head.1
    have memY : y ∈ (h + 16#64) :: x :: y :: ys := by simp
    have some := space.live memY
    have node := now.table.nodes y (.head _)
    have ⟨tail, tailFixed⟩ := node.tail
    have value := node.code
    have place2 := space.place (lt y)
    have index := shift_three (bucketOf n (name y))
    have lead := row.leader (a := y) rfl
    have differ : bucketOf n (name y) ≠ bucketOf n (name x) := fun eq =>
      space.live memL (lead.symm.trans ((congrArg _ eq).trans empty))
    have other := space.between differ (lt y) (lt x)
    have offX2 := space.away memX (lt y)
    have offL2 := space.away memL (lt y)
    rv_run code 98
    refine leads_branch (fun no => absurd no some) fun _ => ?_
    rv_run code 188
    rw [bucket_word space.some space.few]
    rv_run code 192
    rw [index]
    rv_run code 98
    refine .done ⟨rfl, x :: y :: ys, .refl _, ?_, changes_store (changes_store (changes_store
      (changes_store .refl .refl (by simp) _) .refl (.head _) _)
      (part_slice (n := 8 * n) (by have := lt y; omega)) (by simp) _)
      (part_slice (n := 8 * n) (by have := lt x; omega)) (by simp) _, ?_⟩
    · refine row.front (fun z _ => lt z) once' (fun z at_ => space.live (olds z at_)) empty ?_ ?_
        (fun z at_ => ?_) ?_ (fun z at_ => ?_) fun i lt' ne one => ?_
      · rv_fact
      · rv_fact
      · have memZ : z ∈ (h + 16#64) :: x :: y :: ys := olds z (List.mem_cons_of_mem _ at_)
        have gap1 := space.apart_links memX memZ
          (fun eq => new (eq.symm ▸ List.mem_cons_of_mem _ at_))
        have gap2 := space.apart_links memL memZ
          (fun eq => (List.nodup_cons.mp once').1 (eq ▸ at_))
        have gap3 := space.away memZ (lt x)
        have gap4 := space.away memZ (lt y)
        rv_fact
      · simp only [bucketWord]
        rv_fact
        simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
      · obtain rfl : y = z := by simpa using at_
        simp only [bucketWord]
        rv_fact
        simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
      · have gap1 := space.between ne lt' (lt x)
        have gap2 := space.between (one y rfl) lt' (lt y)
        have gap3 := space.away memX lt'
        have gap4 := space.away memL lt'
        simp only [bucketWord]
        rv_fact
    · dsimp only
      rv_keeps

set_option maxRecDepth 65536 in
/-- The function counts the new node and returns it. -/
private theorem insert_end (site : AddSite p lib H h b n ks name x cell r m)
    (now : Linking p lib H h c n' ks' name x cell r u heap) (perm : ks'.Perm ks)
    (gone : List (Word × Nat)) (old : gone = [] ∨ gone = oldArray h b n)
    (since : Since H gone (addRanges h b n ks x r) (units (8 * (4 * ks.length + 32))) m heap)
    (new : c = b ∧ n' = n ∨ Unused H m (c, 8 * n')) {t : State}
    (joined : Joined h c n' ks' name x u heap t) :
    Leads p lib t (Handed H ⟨coreRV64HeaderInsertBase, r, m⟩
      (oldArray h b n ++ addRanges h b n ks x r) fun q out => q 10 = x ∧
        ∃ c n' ks' gone, ks'.Perm (x :: ks) ∧ (gone = [] ∨ gone = oldArray h b n) ∧
          (c = b ∧ n' = n ∨ Unused H m (c, 8 * n')) ∧
          Since H gone (addRanges h b n ks x r) (units (8 * (4 * ks.length + 32))) m out ∧
          ∀ S : List (Word × Nat), (∀ s ∈ S, Part s (x + 8#64, 192)) → (∀ s ∈ nodeSeal x, s ∈ S) →
            TableAt (p.sealed S) H h c n' ks' name out) := by
  obtain ⟨_, _, heaps, bytes, growth, link, stack, stackTaken, _, more, gap, own, live,
    nodeStack, nodeGap, key, fresh, r10, r11, r12, r13, r14, room⟩ := site
  obtain ⟨_, v, mid⟩ := t
  obtain ⟨at_, ks2, perm2, row, changes, kept⟩ := joined
  obtain rfl := at_
  dsimp only at row changes kept
  have space := now.space own nodeStack
  have object := now.table.object
  have objectGap : Apart (r 2 - 4240#64, 4240) (h, 56) := gap _ (.head _)
  have size := now.table.size
  have write : ∀ q ∈ (h + 16#64, 8) :: (c, 8 * n') :: (x, 8) :: ks'.map fun y => (y, 8),
      Span p.writable q.1 q.2 := by
    intro q mem
    simp only [List.mem_cons, List.mem_map] at mem
    rcases mem with rfl | rfl | rfl | ⟨y, mem, rfl⟩
    · exact (space.own (.head _)).write
    · exact space.array.write
    · exact (space.own (by simp)).write
    · exact (space.own (by simp [mem])).write
  have same1 := changes_frozen (p := p) changes write
  have clear {a : Word} {k : Nat} (one : Apart (h + 16#64, 8) (a, k))
      (two : Apart (c, 8 * n') (a, k)) (three : ∀ y ∈ x :: ks', Apart (y, 200) (a, k)) :
      Copy heap mid a a k := by
    refine changes_copy changes fun q mem => ?_
    simp only [List.mem_cons, List.mem_map] at mem
    rcases mem with rfl | rfl | rfl | ⟨y, mem, rfl⟩
    · exact one
    · exact two
    · exact (three _ (.head _)).mono (by region)
    · exact (three _ (List.mem_cons_of_mem _ mem)).mono (by region)
  have top : Part (r 2 - 56#64, 56) (r 2 - 4240#64, 4240) := by region
  have stay : Copy heap mid (r 2 - 56#64) (r 2 - 56#64) 56 := by
    refine clear (by region) ((now.gap (c, 8 * n') (by simp [tableParts])).mono top).symm
      fun y mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (nodeStack.mono top).symm
    · exact ((now.gap (y, 200) (by simp [tableParts, mem])).mono top).symm
  have nodeObject : Apart (x, 200) (h, 56) := nodeGap _ (.head _)
  have first := (List.pairwise_cons.mp now.table.apart).1
  have count : Copy heap mid (h + 24#64) (h + 24#64) 8 := by
    refine clear (by region) ((first (c, 8 * n') (.head _)).symm.mono_right (by region))
      fun y mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact nodeObject.mono_right (by region)
    · exact (first (y, 200) (by simp [mem])).symm.mono_right (by region)
  have frame := now.frame.copied same1 stay
  clear stay
  have ⟨host, code, s1, s8, s9, s18, s19, s20, sg⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _, null⟩ := host
  have code' := code .headerInsert
  have u2 := now.u2
  have u8 := now.u8
  have u18 := now.u18
  have u20 := now.u20
  have kept' := now.kept
  have next : BitVec.ofNat 64 ks'.length + 1#64 = BitVec.ofNat 64 (ks'.length + 1) :=
    (BitVec.ofNat_add ..).symm
  rv_run code'
  rw [next]
  refine leads_pause (known := fun out => Changes [(h + 24#64, 8)] mid out ∧
    readLE out (h + 24#64) 8 = BitVec.ofNat 64 (ks'.length + 1)) ⟨by region, by rv_fact⟩ ?_
  rintro out ⟨stores, total⟩
  have same2 := changes_frozen (p := p) stores (by simpa using by region)
  have frame := frame.copied same2 (changes_copy stores (by simpa using by region))
  have ⟨host, code, s1, s8, s9, s18, s19, s20, sg⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _, null⟩ := host
  have code' := code .headerInsert
  have full : Changes (linkRanges h c n' ks' x) heap out := by
    refine (changes_parts changes fun q mem => ?_).trans (changes_parts stores fun q mem => ?_)
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, .head _, by region⟩
      · exact ⟨q, List.mem_cons_of_mem _ mem, .refl⟩
    · exact ⟨_, .head _, List.mem_singleton.mp mem ▸ by region⟩
  have row' : RowAt out c (h + 16#64) n' (fun x => bucketOf n' (name x)) ks2 := by
    refine row.copied (changes_copy stores (by simpa using by region)) (fun y mem => ?_) ?_
      fun y _ => Nat.mod_lt _ now.table.some
    · refine changes_copy stores fun q one => ?_
      rw [List.mem_singleton.mp one]
      rcases List.mem_cons.mp (perm2.mem_iff.mp mem) with rfl | mem
      · exact ((nodeObject.mono (by region)).mono_right (by region)).symm
      · exact ((first (y, 200) (by simp [mem])).mono (by region)).mono_right (by region)
    · refine changes_copy stores fun q one => ?_
      rw [List.mem_singleton.mp one]
      exact (first (c, 8 * n') (.head _)).mono (by region)
  have result (S : List (Word × Nat)) (inside : ∀ s ∈ S, Part s (x + 8#64, 192))
      (covers : ∀ s ∈ nodeSeal x, s ∈ S) : TableAt (p.sealed S) H h c n' ks2 name out :=
    now.table.added full row' perm2 total (by rw [perm.length_eq]; exact more) own now.live now.key
      now.code (by rwa [(perm.map name).mem_iff]) now.nodeGap inside covers
  have last : Since H gone (addRanges h b n ks x r) (units (8 * (4 * ks.length + 32))) m out := by
    refine (since.after (.changes full (now.table.linkOwned now.live)) fun q mem => ?_).less
      (by omega)
    simp only [linkRanges, List.mem_cons, List.mem_map] at mem
    rcases mem with rfl | rfl | rfl | ⟨y, mem, rfl⟩
    · exact .inl ⟨(h, 48), by simp, by region⟩
    · rcases new with ⟨rfl, rfl⟩ | fresh
      · exact .inl ⟨(c, 8 * n'), by simp, .refl⟩
      · exact .inr fresh
    · exact .inl ⟨(x, 8), by simp, .refl⟩
    · exact .inl ⟨(y, 8), by simp [addRanges, perm.mem_iff.mp mem], .refl⟩
  rv_run code'
  refine handed_back link rfl (by rv_fact) (by rv_keeps) (last.keeps.parts ?_)
    ⟨by rv_fact, c, n', ks2, gone, perm2.trans (perm.cons _), old, new, last, result⟩
  intro q mem
  rcases List.mem_append.mp mem with mem | mem
  · rcases old with rfl | rfl
    · exact absurd mem List.not_mem_nil
    · exact ⟨q, List.mem_append_left _ mem, .refl⟩
  · exact ⟨q, List.mem_append_right _ mem, .refl⟩

/-- The function adds the node to the table. The table may move to a larger array. From then on
the program does not write the block hash and the hash code of the node, nor any other bytes `S`
behind its link that it does not want to write any more. -/
theorem leads_headerInsert (site : AddSite p lib H h b n ks name x cell r m) :
    Leads p lib ⟨coreRV64HeaderInsertBase, r, m⟩ (Handed H ⟨coreRV64HeaderInsertBase, r, m⟩
      (oldArray h b n ++ addRanges h b n ks x r) fun q out => q 10 = x ∧
        ∃ c n' ks' gone, ks'.Perm (x :: ks) ∧ (gone = [] ∨ gone = oldArray h b n) ∧
          (c = b ∧ n' = n ∨ Unused H m (c, 8 * n')) ∧
          Since H gone (addRanges h b n ks x r) (units (8 * (4 * ks.length + 32))) m out ∧
          ∀ S : List (Word × Nat), (∀ s ∈ S, Part s (x + 8#64, 192)) → (∀ s ∈ nodeSeal x, s ∈ S) →
            TableAt (p.sealed S) H h c n' ks' name out) := by
  refine (insert_ask site).bind fun ⟨_, u, heap⟩ ⟨at_, frame, same, changes, answer, u2, u8, u9,
    u18, u19, u20, kept⟩ => ?_
  obtain rfl := at_
  have ready : Leads p lib ⟨coreRV64HeaderInsertBase + 60#64, u, heap⟩
      (Ready p lib H h b n ks name x cell r m) := by
    rcases answer with no | ⟨yes, n', many, dense, u11⟩
    · exact insert_same site frame same changes no u2 u8 u9 u18 u19 u20 kept
    · exact insert_grow site frame same changes yes many dense u11 u2 u8 u18 u19 u20 kept
  refine ready.bind fun t ⟨c, n', ks', gone, perm, now, at_, old, _, since, new⟩ => ?_
  rw [show t = ⟨t.pc, t.regs, t.mem⟩ from rfl, at_]
  have space := now.space site.own site.nodeStack
  exact leads_branch
    (fun empty => (join_empty now space empty).bind fun t joined =>
      insert_end site now perm gone old since new joined)
    fun used => (join_used now space used).bind fun t joined =>
      insert_end site now perm gone old since new joined

end BtcLean.Impl.ISA.RV64.Chain
