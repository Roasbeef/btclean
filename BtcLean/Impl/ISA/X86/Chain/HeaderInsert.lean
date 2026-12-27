import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.Added
import BtcLean.Impl.ISA.X86.Chain.HeaderRehash
import BtcLean.Impl.ISA.X86.Chain.HeaderTable.AddSite
import BtcLean.Impl.ISA.X86.Chain.HeaderTable.Linking
import BtcLean.Impl.ISA.X86.Chain.Sealed

/-!
  # The insertion into the table of all headers in Core on x86-64

  Checked claims:
  * `leads_headerInsert`: the table then also has the new node.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding Host GrowFrame GrowSite RehashSite Handed Reached reached
  leads_headerRehash leads_headerMove leads_clear leads_new leads_delete leads_pause handed_back
  rehashRanges
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {h b c x fs : Word}
  {n n' : Nat} {ks ks' : List Word} {name : Word → Hash256} {m heap : Memory}
  {r u v : Nat → Word} {f g : Flags}

set_option maxRecDepth 65536 in
/-- The question whether the table grows. -/
private theorem insert_ask (site : AddSite p lib H h b n ks name x fs r m) :
    Leads p lib ⟨coreAMD64HeaderInsertBase, r, f, m, fs⟩
      (Reached (coreAMD64HeaderInsertBase + 68#64) fs fun u heap => GrowFrame p fs r m heap ∧
        Frozen (user p) m heap ∧ Changes [(r 4 - 4232#64, 4232), (h + 40#64, 8)] m heap ∧
        ((u 0).setWidth 8 = 0#8 ∨ (u 0).setWidth 8 ≠ 0#8 ∧ ∃ n', 2 ≤ n' ∧
          n' ≤ 4 * ks.length + 32 ∧ u 2 = BitVec.ofNat 64 n') ∧ u 4 = r 4 - 56#64 ∧ u 3 = h ∧
        u 13 = BitVec.ofNat 64 (bucketOf n (name x)) ∧ u 5 = x ∧ u 12 = hashCode (name x) ∧
        Forward u ∧ Keeps [14, 15] u r) := by
  obtain ⟨host, code, heaps, growth, link, df, stack, top, stackTaken, table, more, gap, own, live,
    nodeStack, nodeGap, key, fresh, r7, r6, r2, r1, r8, room⟩ := site
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .headerInsert
  have object : Owned (reads p) (writes p) 8 (h, 56) := table.object
  have count := table.count
  have size := table.size
  have factor := table.factor
  have objectGap : Apart (r 4 - 4232#64, 4240) (h, 56) := gap _ (.head _)
  have later : Later (user p) m m := .refl
  have few := table.few
  have small := table.small
  x_run code' 68
  x_call (leads_growth (n := n) (k := ks.length) growth
    (factor := Eq.trans (b := readLE m (h + 32#64) 4) (by x_fact) factor)
    (small := by omega)) with q heap changes answer
  refine reached ⟨?_, by assumption, by region, answer, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> x_fact
  all_goals x_fact

/-- What the function may change apart from a returned array. -/
abbrev addRanges (h b : Word) (n : Nat) (ks : List Word) (x : Word) (r : Nat → Word) :
    List (Word × Nat) :=
  (r 4 - 4232#64, 4232) :: (h, 48) :: (b, 8 * n) :: (x, 8) :: (x + 192#64, 8) ::
    ks.map fun y => (y, 8)

/-- The table is ready for the new node, maybe with a larger array. -/
private def Ready (p : Permissions) (H : Heap (UserData p)) (h b : Word) (n : Nat)
    (ks : List Word) (name : Word → Hash256) (x fs : Word) (r : Nat → Word) (m : Memory)
    (t : State) : Prop :=
  ∃ c n' ks' gone, ks'.Perm ks ∧ Linking p H h c n' ks' name x fs r m t.regs t.mem ∧
    t.pc = (if bucketWord t.mem c (bucketOf n' (name x)) = 0#64
      then coreAMD64HeaderInsertBase + 176#64 else coreAMD64HeaderInsertBase + 94#64) ∧
    t.fsBase = fs ∧ (gone = [] ∨ gone = oldArray h b n) ∧
    Since H gone (addRanges h b n ks x r) (units (8 * (4 * ks.length + 32))) m t.mem ∧
    (c = b ∧ n' = n ∨ Unused H m (c, 8 * n'))

set_option maxRecDepth 65536 in
/-- The table does not grow. -/
private theorem insert_same (site : AddSite p lib H h b n ks name x fs r m)
    (frame : GrowFrame p fs r m heap) (same : Frozen (user p) m heap)
    (changes : Changes [(r 4 - 4232#64, 4232), (h + 40#64, 8)] m heap)
    (no : (u 0).setWidth 8 = 0#8) (u4 : u 4 = r 4 - 56#64) (u3 : u 3 = h)
    (u13 : u 13 = BitVec.ofNat 64 (bucketOf n (name x))) (u5 : u 5 = x)
    (u12 : u 12 = hashCode (name x)) (df : Forward u) (kept : Keeps [14, 15] u r) :
    Leads p lib ⟨coreAMD64HeaderInsertBase + 68#64, u, g, heap, fs⟩
      (Ready p H h b n ks name x fs r m) := by
  obtain ⟨host, _, heaps, growth, link, df0, stack, top, stackTaken, table, more, gap, own, live,
    nodeStack, nodeGap, key, fresh, r7, r6, r2, r1, r8, room⟩ := site
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨code, back, s13, s12, s5, s3, sg⟩ := frame
  have code' := code .headerInsert
  have object : Owned (reads p) (writes p) 8 (h, 56) := table.object
  have objectGap : Apart (r 4 - 4232#64, 4240) (h, 56) := gap _ (.head _)
  have nodeObject : Apart (x, 200) (h, 56) := nodeGap _ (.head _)
  have start := table.start
  have index := shift_three (bucketOf n (name x))
  have few := table.few
  have some := table.some
  have lt : bucketOf n (name x) < n := Nat.mod_lt _ some
  have array : Owned (reads p) (writes p) 8 (b, 8 * n) := table.array
  have place : Owned (reads p) (writes p) 8 (b + BitVec.ofNat 64 (8 * bucketOf n (name x)), 8) :=
    ⟨shown_word array.toShown lt, array.write.field _ 8 (by omega)⟩
  have low : Part (r 4 - 4232#64, 4232) (r 4 - 4232#64, 4240) := .head (by decide)
  x_run code' 72
  refine leads_branch (fun _ => ?_) fun yes => absurd no yes
  x_run code' 86
  rw [index]
  refine leads_pause (known := fun mid => Changes [(x + 192#64, 8)] heap mid ∧
    readLE mid (x + 192#64) 8 = hashCode (name x)) ⟨by region, by x_fact⟩ ?_
  rintro mid ⟨stores, hash⟩
  have same1 := changes_frozen (p := user p) stores (by simpa using by region)
  have still : Copy heap mid (r 4 - 56#64) (r 4 - 56#64) 64 :=
    changes_copy stores (by simpa using by region)
  have frame := frame.copied host same1 still
  have code' := frame.code .headerInsert
  have total : Changes [(r 4 - 4232#64, 4232), (h + 40#64, 8), (x + 192#64, 8)] m mid :=
    (changes_parts changes (by simpa using ⟨.inl .refl, .inr (.inl .refl)⟩)).trans
      (changes_parts stores (by simpa using .inr (.inr .refl)))
  have step : Since H [] _ 0 m mid := .changes total (by
    simpa using ⟨taken_part stackTaken low,
      taken_part table.taken (show Part (h + 40#64, 8) (h, 56) by region),
      taken_part (H.inside _ _ _ live) (show Part (x + 192#64, 8) (x, 200) by region)⟩)
  have part : Part (x + 192#64, 8) (x, 200) := by region
  have table' : TableAt (user p) H h b n ks name mid := by
    refine table.stepped step (same.trans same1) (fun zero => null zero.2) fun q mem => ?_
    rcases (by simpa using mem : _ ∨ _ ∨ _) with rfl | rfl | rfl
    · exact .inr fun q mem => (gap q (List.mem_cons_of_mem _ mem)).mono low
    · exact .inl .refl
    · exact .inr fun q mem => (nodeGap q (List.mem_cons_of_mem _ mem)).mono part
  have text : Copy m mid (x + 8#64) (x + 8#64) 32 :=
    changes_copy total (by simpa using ⟨by region, by region, by region⟩)
  x_run code' 94 176
  refine .done ⟨b, n, ks, [], .refl _, ?_, rfl, rfl, .inl rfl, ?_, .inl ⟨rfl, rfl⟩⟩
  · exact
      { frame := frame
        table := table'
        gap := gap
        live := step.blocks _ _ (by decide) (host.live (by region)) live (by simp)
        nodeGap := nodeGap
        key := fun i lt => (text i ((name x).length_val ▸ lt)).trans (key i lt)
        code := hash
        u4 := by x_fact
        u3 := by x_fact
        u1 := by x_fact
        u6 := by x_fact
        u0 := by x_fact
        u5 := by x_fact
        forward := by x_fact
        kept := by
          dsimp only
          x_keeps }
  · refine (step.parts fun q mem => ?_).less (by omega)
    rcases (by simpa using mem : _ ∨ _ ∨ _) with rfl | rfl | rfl
    · exact ⟨_, .head _, .refl⟩
    · exact ⟨(h, 48), by simp, by region⟩
    · exact ⟨(x + 192#64, 8), by simp, .refl⟩

set_option maxRecDepth 65536 in
/-- The table grows. -/
private theorem insert_grow (site : AddSite p lib H h b n ks name x fs r m)
    (frame : GrowFrame p fs r m heap) (same : Frozen (user p) m heap)
    (changes : Changes [(r 4 - 4232#64, 4232), (h + 40#64, 8)] m heap)
    (yes : (u 0).setWidth 8 ≠ 0#8) (many : 2 ≤ n') (dense : n' ≤ 4 * ks.length + 32)
    (u2 : u 2 = BitVec.ofNat 64 n') (u4 : u 4 = r 4 - 56#64) (u3 : u 3 = h) (u5 : u 5 = x)
    (u12 : u 12 = hashCode (name x)) (df : Forward u) (kept : Keeps [14, 15] u r) :
    Leads p lib ⟨coreAMD64HeaderInsertBase + 68#64, u, g, heap, fs⟩
      (Ready p H h b n ks name x fs r m) := by
  obtain ⟨host, _, heaps, growth, link, df0, stack, top, stackTaken, table, more, gap, own, live,
    nodeStack, nodeGap, key, fresh, r7, r6, r2, r1, r8, room⟩ := site
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨code, back, s13, s12, s5, s3, sg⟩ := frame
  have code' := code .headerInsert
  have object : Owned (reads p) (writes p) 8 (h, 56) := table.object
  have objectGap : Apart (r 4 - 4232#64, 4240) (h, 56) := gap _ (.head _)
  have nodeObject : Apart (x, 200) (h, 56) := nodeGap _ (.head _)
  have low : Part (r 4 - 4232#64, 4232) (r 4 - 4232#64, 4240) := .head (by decide)
  x_run code' 72
  refine leads_branch (fun no => absurd no yes) fun _ => ?_
  x_run code' 72
  refine leads_pause (known := fun mid => Changes [(r 4 - 64#64, 8)] heap mid ∧
    readLE mid (r 4 - 64#64) 8 = 2235342#64) ⟨by region, by x_fact⟩ ?_
  rintro mid ⟨stores, ret⟩
  have same1 := changes_frozen (p := user p) stores (by simpa using by region)
  have still : Copy heap mid (r 4 - 56#64) (r 4 - 56#64) 64 :=
    changes_copy stores (by simpa using by region)
  have frame := frame.copied host same1 still
  have code' := frame.code .headerInsert
  have total : Changes [(r 4 - 4232#64, 4232), (h + 40#64, 8)] m mid :=
    changes.trans (changes_parts stores (by simpa using .inl (by region)))
  have step : Since H [] _ 0 m mid := .changes total (by
    simpa using ⟨taken_part stackTaken low,
      taken_part table.taken (show Part (h + 40#64, 8) (h, 56) by region)⟩)
  have table' : TableAt (user p) H h b n ks name mid := by
    refine table.stepped step (same.trans same1) (fun zero => null zero.2) fun q mem => ?_
    rcases (by simpa using mem : _ ∨ _) with rfl | rfl
    · exact .inr fun q mem => (gap q (List.mem_cons_of_mem _ mem)).mono low
    · exact .inl .refl
  have call : Part (r 4 - 4232#64, 4176) (r 4 - 4232#64, 4240) := .head (by decide)
  have deep : r 4 - 64#64 - 4168#64 = r 4 - 4232#64 := by rw [BitVec.sub_sub]; rfl
  have cheap : units (8 * n') ≤ units (8 * (4 * ks.length + 32)) := by
    unfold units
    omega
  have room' : ∃ k, H.room mid (k + units (8 * n')) := by
    obtain ⟨k, all⟩ := step.left (d := units (8 * (4 * ks.length + 32))) (by simpa using room)
    refine ⟨k, room_fewer (n := units (8 * (4 * ks.length + 32)) - units (8 * n')) ?_⟩
    rwa [Nat.add_assoc, Nat.add_sub_cancel' cheap]
  have code := frame.code
  have lift : r 4 + 18446744073709551552#64 - 4168#64 = r 4 - 4232#64 := by bv_omega
  x_heap (leads_headerRehash (h := h) (b := b) (n := n) (n' := n') (ks := ks) (name := name)
    (site := by
      refine ⟨host, code, heaps, ?_, ?_, ?_, ?_, ?_, table', fun q mem => ?_, ?_, ?_, many, dense,
        room'⟩
      · x_side
      · x_side
      · x_side
      · x_side
      · simp only [↓readPut]
        rw [lift]
        exact step.owned (taken_part stackTaken call)
      · simp only [↓readPut]
        rw [lift]
        exact (gap q (List.mem_cons_of_mem _ mem)).mono call
      · x_side
      · x_side)) with q out same2 keeps answer
  obtain ⟨c, ks', perm, table2, fresh, since⟩ := answer
  simp only [rehashRanges, ↓readPut, lift] at since
  have frame' := frame
  have nodeOwned : H.Owned mid x 200 := step.owned (H.inside _ _ _ live)
  have clear {a : Word} {k : Nat} (own : H.Owned mid a k)
      (one : Apart (r 4 - 4232#64, 4168) (a, k)) (two : Apart (a, k) (h, 48))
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
  have stay : Copy mid out (r 4 - 56#64) (r 4 - 56#64) 64 := by
    have top : Part (r 4 - 56#64, 64) (r 4 - 4232#64, 4240) := by region
    exact clear (step.owned (taken_part stackTaken top)) (by region) (by region)
      ((gap (b, 8 * n) (by simp [tableParts])).mono top)
      fun y mem => (gap (y, 200) (by simp [tableParts, mem])).mono top
  have low' : Part (r 4 - 4232#64, 4168) (r 4 - 4232#64, 4240) := .head (by decide)
  have node : Copy mid out x x 200 :=
    clear nodeOwned (nodeStack.mono low') (nodeObject.mono_right (by region))
      (nodeGap (b, 8 * n) (by simp [tableParts]))
      fun y mem => nodeGap (y, 200) (by simp [tableParts, mem])
  have frame := frame'.copied host same2 stay
  have code' := frame.code .headerInsert
  have start := table2.start
  have count := table2.count
  have index := shift_three (bucketOf n' (name x))
  have few := table2.few
  have some := table2.some
  have divides := bucket_divides some few
  have lt : bucketOf n' (name x) < n' := Nat.mod_lt _ some
  have array : Owned (reads p) (writes p) 8 (c, 8 * n') := table2.array
  have place : Owned (reads p) (writes p) 8 (c + BitVec.ofNat 64 (8 * bucketOf n' (name x)), 8) :=
    ⟨shown_word array.toShown lt, array.write.field _ 8 (by omega)⟩
  x_run code' 72
  rw [bucket_umod some few]
  x_run code' 86
  rw [index]
  refine leads_pause (known := fun fin => Changes [(x + 192#64, 8)] out fin ∧
    readLE fin (x + 192#64) 8 = hashCode (name x)) ⟨by region, by x_fact⟩ ?_
  rintro fin ⟨stores, hash⟩
  have same3 := changes_frozen (p := user p) stores (by simpa using by region)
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
  have table3 := table2.stepped last same3 (fun zero => null zero.2) fun q mem =>
    .inr fun s inside => by
      rw [List.mem_singleton.mp mem]
      exact (nodeGap' s (List.mem_cons_of_mem _ inside)).mono part
  have frame := frame.copied host same3 (changes_copy stores (by simpa using by region))
  have code' := frame.code .headerInsert
  x_run code' 94 176
  have wide : Since H [] (addRanges h b n ks x r) 0 m mid := step.parts fun q mem => by
    rcases (by simpa using mem : _ ∨ _) with rfl | rfl
    · exact ⟨_, .head _, .refl⟩
    · exact ⟨(h, 48), by simp, by region⟩
  have full := ((wide.before since fun q mem => by
    simp only [List.mem_cons, List.mem_map] at mem
    rcases mem with rfl | rfl | ⟨y, mem, rfl⟩
    · exact ⟨_, .head _, .head (by decide)⟩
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
  refine .done ⟨c, n', ks', _, perm, ?_, rfl, rfl, .inr rfl, full, .inr fresh'⟩
  exact
    { frame := frame
      table := table3
      gap := gap'
      live := last.blocks _ _ (by decide) (host.live (by region)) nodeLive (by simp)
      nodeGap := nodeGap'
      key := fun i lt => (text i ((name x).length_val ▸ lt)).trans (key i lt)
      code := hash
      u4 := by x_fact
      u3 := by x_fact
      u1 := by x_fact
      u6 := by x_fact
      u0 := by x_fact
      u5 := by x_fact
      forward := by x_fact
      kept := by
        dsimp only
        x_keeps }

/-- The new node is in the list. The number of nodes is still the old one. -/
private abbrev Joined (h b : Word) (n : Nat) (ks : List Word) (name : Word → Hash256) (x fs : Word)
    (u : Nat → Word) (heap : Memory) (t : State) : Prop :=
  t.pc = coreAMD64HeaderInsertBase + 107#64 ∧ t.fsBase = fs ∧ ∃ ks' : List Word,
    ks'.Perm (x :: ks) ∧ RowAt t.mem b (h + 16#64) n (fun x => bucketOf n (name x)) ks' ∧
    Changes ((h + 16#64, 8) :: (b, 8 * n) :: (x, 8) :: ks.map fun y => (y, 8)) heap t.mem ∧
    Keeps [3, 4, 5, 14, 15, 48] t.regs u

set_option maxRecDepth 65536 in
/-- The bucket is not empty. -/
private theorem join_used (now : Linking p H h b n ks name x fs r m u heap)
    (space : LinkSpace (user p) h b n (x :: ks) fun _ => r 4 + 8#64)
    (used : bucketWord heap b (bucketOf n (name x)) ≠ 0#64) :
    Leads p lib ⟨coreAMD64HeaderInsertBase + 94#64, u, g, heap, fs⟩
      (Joined h b n ks name x fs u heap) := by
  have code' := now.frame.code .headerInsert
  have row := now.table.row
  have u3 := now.u3
  have u1 := now.u1
  have u0 := now.u0
  have u5 := now.u5
  have lt (y : Word) : bucketOf n (name y) < n := Nat.mod_lt _ space.some
  have at_ := row.word_mem used (lt x)
  obtain ⟨a, e⟩ : ∃ a, readLE heap (b + BitVec.ofNat 64 (8 * bucketOf n (name x))) 8 = a :=
    ⟨_, rfl⟩
  simp only [bucketWord] at at_ used u0
  rw [e] at at_ used u0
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
  have place1 : Owned (reads p) (writes p) 8 _ := space.place (lt x)
  have next : Owned (reads p) (writes p) 8 (x, 8) := space.own memX
  have front : Owned (reads p) (writes p) 8 (a, 8) := space.own memA
  have offX := space.away memX (lt x)
  have offA := space.away memA (lt x)
  have offAX := space.apart_links memA memX fun eq => new (eq ▸ at_)
  x_run code' 107
  have words (i : Nat) (lt' : i < n) : bucketWord
      (storeLE 8 (storeLE 8 heap x (readLE heap a 8)) a x) b i = bucketWord heap b i := by
    have gap1 := space.away memX lt'
    have gap2 := space.away memA lt'
    simp only [bucketWord]
    x_fact
  obtain ⟨ks', perm, row'⟩ := row.into (x := x)
    (heap := storeLE 8 (storeLE 8 heap x (readLE heap a 8)) a x) (fun z _ => lt z) once'
    (by simp only [bucketWord]; rw [e]; exact used) (lt x)
    (by simp only [bucketWord]; rw [e]; x_fact) (by simp only [bucketWord]; rw [e]; x_fact)
    (fun z at_ ne => by
      simp only [bucketWord] at ne
      rw [e] at ne
      have gap1 := space.apart_links memX (olds z at_) fun eq => new (eq ▸ at_)
      have gap2 := space.apart_links memA (olds z at_) ne.symm
      x_fact)
    words
  refine .done ⟨rfl, rfl, ks', perm, row', ?_, ?_⟩
  · refine changes_store (changes_store .refl .refl (by simp) _) .refl ?_ _
    rcases List.mem_cons.mp at_ with rfl | mem
    · exact .head _
    · simp [mem]
  · dsimp only
    x_keeps

set_option maxRecDepth 65536 in
/-- The bucket is empty. -/
private theorem join_empty (now : Linking p H h b n ks name x fs r m u heap)
    (space : LinkSpace (user p) h b n (x :: ks) fun _ => r 4 + 8#64)
    (empty : bucketWord heap b (bucketOf n (name x)) = 0#64) :
    Leads p lib ⟨coreAMD64HeaderInsertBase + 176#64, u, g, heap, fs⟩
      (Joined h b n ks name x fs u heap) := by
  have code' := now.frame.code .headerInsert
  have row := now.table.row
  have count := now.table.count
  have u3 := now.u3
  have u1 := now.u1
  have u6 := now.u6
  have u5 := now.u5
  have object : Owned (reads p) (writes p) 8 (h, 56) := now.table.object
  have lt (y : Word) : bucketOf n (name y) < n := Nat.mod_lt _ space.some
  have memL : h + 16#64 ∈ (h + 16#64) :: x :: ks := .head _
  have memX : x ∈ (h + 16#64) :: x :: ks := by simp
  have once : ((h + 16#64) :: x :: ks).Nodup := nodup_parts space.apart
  have once' : ((h + 16#64) :: ks).Nodup := (once.sublist (by simp))
  have new : x ∉ (h + 16#64) :: ks := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at once ⊢
    exact ⟨fun eq => once.1.1 eq.symm, once.2.1⟩
  have place1 : Owned (reads p) (writes p) 8 _ := space.place (lt x)
  have next : Owned (reads p) (writes p) 8 (x, 8) := space.own memX
  have front : Owned (reads p) (writes p) 8 (h + 16#64, 8) := space.own memL
  have offX := space.away memX (lt x)
  have offL := space.away memL (lt x)
  have offLX := space.apart_links memL memX fun eq => new (eq ▸ .head _)
  have offObject : Apart (x, 200) (h, 56) := now.nodeGap _ (.head _)
  have olds (z : Word) (mem : z ∈ (h + 16#64) :: ks) : z ∈ (h + 16#64) :: x :: ks := by
    simp only [List.mem_cons] at mem ⊢
    tauto
  have few := space.few
  have divides := bucket_divides space.some few
  have head := row.chain
  cases ks with
  | nil =>
    have head : readLE heap (h + 16#64) 8 = 0#64 := head
    x_run code' 214 107
    x_run code' 107
    refine .done ⟨rfl, rfl, [x], .refl _, ?_, changes_store (changes_store (changes_store .refl
      .refl (by simp) _) .refl (.head _) _) (part_slice (n := 8 * n) (by have := lt x; omega))
      (by simp) _, ?_⟩
    · refine row.front (by simp) (by simp) (by simpa using space.live memL) empty ?_ ?_ (by simp)
        ?_ (by simp) fun i lt' ne _ => ?_
      · x_fact
      · x_fact
      · simp only [bucketWord]
        x_fact
        simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
      · have gap1 := space.between ne lt' (lt x)
        have gap2 := space.away memX lt'
        have gap3 := space.away memL lt'
        simp only [bucketWord]
        x_fact
    · dsimp only
      x_keeps
  | cons y ys =>
    have head : readLE heap (h + 16#64) 8 = y := head.1
    have memY : y ∈ (h + 16#64) :: x :: y :: ys := by simp
    have some := space.live memY
    have node := now.table.nodes y (.head _)
    have ⟨tail, tailFixed⟩ := node.tail.user
    have value := node.code
    have place2 : Owned (reads p) (writes p) 8 _ := space.place (lt y)
    have index := shift_three (bucketOf n (name y))
    have lead := row.leader (a := y) rfl
    have differ : bucketOf n (name y) ≠ bucketOf n (name x) := fun eq =>
      space.live memL (lead.symm.trans ((congrArg _ eq).trans empty))
    have other := space.between differ (lt y) (lt x)
    have offX2 := space.away memX (lt y)
    have offL2 := space.away memL (lt y)
    x_run code' 214 107
    refine leads_branch (fun no => absurd no some) fun _ => ?_
    x_run code' 210
    rw [bucket_umod space.some space.few]
    x_run code' 214
    rw [index] at code' ⊢
    x_run code' 107
    refine .done ⟨rfl, rfl, x :: y :: ys, .refl _, ?_, changes_store (changes_store (changes_store
      (changes_store .refl .refl (by simp) _) .refl (.head _) _)
      (part_slice (n := 8 * n) (by have := lt y; omega)) (by simp) _)
      (part_slice (n := 8 * n) (by have := lt x; omega)) (by simp) _, ?_⟩
    · refine row.front (fun z _ => lt z) once' (fun z at_ => space.live (olds z at_)) empty ?_ ?_
        (fun z at_ => ?_) ?_ (fun z at_ => ?_) fun i lt' ne one => ?_
      · x_fact
      · x_fact
      · have memZ : z ∈ (h + 16#64) :: x :: y :: ys := olds z (List.mem_cons_of_mem _ at_)
        have gap1 := space.apart_links memX memZ
          (fun eq => new (eq.symm ▸ List.mem_cons_of_mem _ at_))
        have gap2 := space.apart_links memL memZ
          (fun eq => (List.nodup_cons.mp once').1 (eq ▸ at_))
        have gap3 := space.away memZ (lt x)
        have gap4 := space.away memZ (lt y)
        x_fact
      · simp only [bucketWord]
        x_fact
        simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
      · obtain rfl : y = z := by simpa using at_
        simp only [bucketWord]
        x_fact
        simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
      · have gap1 := space.between ne lt' (lt x)
        have gap2 := space.between (one y rfl) lt' (lt y)
        have gap3 := space.away memX lt'
        have gap4 := space.away memL lt'
        simp only [bucketWord]
        x_fact
    · dsimp only
      x_keeps

set_option maxRecDepth 65536 in
/-- The function counts the new node and returns it. -/
private theorem insert_end (site : AddSite p lib H h b n ks name x fs r m)
    (now : Linking p H h c n' ks' name x fs r m u heap) (perm : ks'.Perm ks)
    (gone : List (Word × Nat)) (old : gone = [] ∨ gone = oldArray h b n)
    (since : Since H gone (addRanges h b n ks x r) (units (8 * (4 * ks.length + 32))) m heap)
    (new : c = b ∧ n' = n ∨ Unused H m (c, 8 * n')) {t : State}
    (joined : Joined h c n' ks' name x fs u heap t) :
    Leads p lib t (Handed H ⟨coreAMD64HeaderInsertBase, r, f, m, fs⟩
      (oldArray h b n ++ addRanges h b n ks x r) fun q out => q 0 = x ∧
        ∃ c n' ks' gone, ks'.Perm (x :: ks) ∧ (gone = [] ∨ gone = oldArray h b n) ∧
          (c = b ∧ n' = n ∨ Unused H m (c, 8 * n')) ∧
          Since H gone (addRanges h b n ks x r) (units (8 * (4 * ks.length + 32))) m out ∧
          ∀ S : List (Word × Nat), (∀ s ∈ S, Part s (x + 8#64, 192)) → (∀ s ∈ nodeSeal x, s ∈ S) →
            TableAt (user (p.sealed S)) H h c n' ks' name out) := by
  obtain ⟨host, _, heaps, growth, link, df0, stack, top0, stackTaken, _, more, gap, own, live,
    nodeStack, nodeGap, key, fresh, r7, r6, r2, r1, r8, room⟩ := site
  obtain ⟨_, v, g, mid, _⟩ := t
  obtain ⟨rfl, rfl, ks2, perm2, row, changes, kept⟩ := joined
  dsimp only at row changes kept host now ⊢
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have space := now.space host own nodeStack
  have object : Owned (reads p) (writes p) 8 (h, 56) := now.table.object
  have objectGap : Apart (r 4 - 4232#64, 4240) (h, 56) := gap _ (.head _)
  have size := now.table.size
  have write : ∀ q ∈ (h + 16#64, 8) :: (c, 8 * n') :: (x, 8) :: ks'.map fun y => (y, 8),
      RV64.Span (user p).writable q.1 q.2 := by
    intro q mem
    simp only [List.mem_cons, List.mem_map] at mem
    rcases mem with rfl | rfl | rfl | ⟨y, mem, rfl⟩
    · exact (space.own (.head _)).write
    · exact space.array.write
    · exact (space.own (by simp)).write
    · exact (space.own (by simp [mem])).write
  have same1 := changes_frozen (p := user p) changes write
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
  have top : Part (r 4 - 56#64, 64) (r 4 - 4232#64, 4240) := by region
  have stay : Copy heap mid (r 4 - 56#64) (r 4 - 56#64) 64 := by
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
  have frame := now.frame.copied host same1 stay
  clear stay
  have ⟨code, back, s13, s12, s5, s3, sg⟩ := frame
  have code' := code .headerInsert
  have u4 := now.u4
  have u3 := now.u3
  have u5 := now.u5
  have df := now.forward
  have kept' := now.kept
  have next : BitVec.ofNat 64 ks'.length + 1#64 = BitVec.ofNat 64 (ks'.length + 1) :=
    (BitVec.ofNat_add ..).symm
  x_run code' 112
  rw [next]
  refine leads_pause (known := fun out => Changes [(h + 24#64, 8)] mid out ∧
    readLE out (h + 24#64) 8 = BitVec.ofNat 64 (ks'.length + 1)) ⟨by region, by x_fact⟩ ?_
  rintro out ⟨stores, total⟩
  have same2 := changes_frozen (p := user p) stores (by simpa using by region)
  have frame := frame.copied host same2 (changes_copy stores (by simpa using by region))
  have ⟨code, back, s13, s12, s5, s3, sg⟩ := frame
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
      (covers : ∀ s ∈ nodeSeal x, s ∈ S) :
      TableAt (user (p.sealed S)) H h c n' ks2 name out := by
    rw [user_sealed]
    exact now.table.added full row' perm2 total (by rw [perm.length_eq]; exact more) own now.live
      now.key now.code (by rwa [(perm.map name).mem_iff]) now.nodeGap inside covers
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
  x_run code'
  x_run code'
  refine handed_back (by x_fact) (by x_fact) (by x_keeps) (by x_side) (last.keeps.parts ?_)
    ⟨by x_fact, c, n', ks2, gone, perm2.trans (perm.cons _), old, new, last, result⟩
  intro q mem
  rcases List.mem_append.mp mem with mem | mem
  · rcases old with rfl | rfl
    · exact absurd mem List.not_mem_nil
    · exact ⟨q, List.mem_append_left _ mem, .refl⟩
  · exact ⟨q, List.mem_append_right _ mem, .refl⟩

/-- The function adds the node to the table. The table may move to a larger array. From then on
the program does not write the block hash and the hash code of the node, nor any other bytes `S`
behind its link that it does not want to write any more. -/
theorem leads_headerInsert (site : AddSite p lib H h b n ks name x fs r m) :
    Leads p lib ⟨coreAMD64HeaderInsertBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64HeaderInsertBase, r, f, m, fs⟩
        (oldArray h b n ++ addRanges h b n ks x r) fun q out => q 0 = x ∧
          ∃ c n' ks' gone, ks'.Perm (x :: ks) ∧ (gone = [] ∨ gone = oldArray h b n) ∧
            (c = b ∧ n' = n ∨ Unused H m (c, 8 * n')) ∧
            Since H gone (addRanges h b n ks x r) (units (8 * (4 * ks.length + 32))) m out ∧
            ∀ S : List (Word × Nat), (∀ s ∈ S, Part s (x + 8#64, 192)) →
              (∀ s ∈ nodeSeal x, s ∈ S) →
                TableAt (user (p.sealed S)) H h c n' ks' name out) := by
  refine (insert_ask site).bind ?_
  rintro ⟨_, u, g, heap, fs⟩ ⟨rfl, rfl, frame, same, changes, answer, u4, u3, u13, u5, u12, df,
    kept⟩
  dsimp only at site frame same changes answer u4 u3 u13 u5 u12 df kept ⊢
  have ready : Leads p lib ⟨coreAMD64HeaderInsertBase + 68#64, u, g, heap, fs⟩
      (Ready p H h b n ks name x fs r m) := by
    rcases answer with no | ⟨yes, n', many, dense, u2⟩
    · exact insert_same site frame same changes no u4 u3 u13 u5 u12 df kept
    · exact insert_grow site frame same changes yes many dense u2 u4 u3 u5 u12 df kept
  refine ready.bind ?_
  rintro ⟨pc, u, g, heap, _⟩ ⟨c, n', ks', gone, perm, now, at_, rfl, old, since, new⟩
  dsimp only at now at_ since ⊢
  rw [at_]
  have space := now.space site.host site.own site.nodeStack
  exact leads_branch
    (fun empty => (join_empty now space empty).bind fun t joined =>
      insert_end site now perm gone old since new joined)
    fun used => (join_used now space used).bind fun t joined =>
      insert_end site now perm gone old since new joined

end BtcLean.Impl.ISA.X86.Chain
