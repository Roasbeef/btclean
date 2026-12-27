import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.Rehashing
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.Remainder

/-!
  # The loop that moves the nodes to a larger header table in Core on RV64

  Checked claims:
  * `leads_headerMove`: after the loop all nodes are in the new array.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {h b cell x : Word} {n : Nat} {ks done rest : List Word}
  {name : Word → Hash256} {m heap : Memory} {r u v : Nat → Word}

/-- One node has moved. The function wrote the ranges `S`. -/
private theorem moved {heap' : Memory} {done' : List Word} {S : List (Word × Nat)}
    (site : GrowSite p h b n ks name r m)
    (now : Rehashing p h b n ks name r m cell done (x :: rest) u heap)
    (writes : Changes S heap heap')
    (inside : ∀ s ∈ S, (∃ y ∈ (h + 16#64) :: ks, s = (y, 8) ∧ y ∉ rest) ∨
      ∃ i < n, s = (b + BitVec.ofNat 64 (8 * i), 8))
    (perm : done'.Perm (x :: done))
    (row : RowAt heap' b (h + 16#64) n (fun x => bucketOf n (name x)) done')
    (v13 : v 13 = rest.headD 0#64)
    (first : ∀ y ∈ done'.head?, v 11 = BitVec.ofNat 64 (bucketOf n (name y)))
    (same : Keeps [2, 3, 4, 6, 8, 9, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27] v u) :
    Rehashing p h b n ks name r m cell done' rest v heap' := by
  obtain ⟨perm0, _, chain, _, u2, u6, u8, u9, u17, u18, u19, kept, frame, changes, later⟩ := now
  have old : Chained heap x rest := by
    rcases chain with ⟨no, _⟩ | ⟨y, ys, eq, _, chain⟩
    · exact absurd no (List.cons_ne_nil _ _)
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact chain
  have mine : ∀ y ∈ rest, y ∈ ks := fun y mem => perm0.subset (by simp [mem])
  have parts : ∀ s ∈ S, ∃ q ∈ (h + 16#64, 8) :: (b, 8 * n) :: ks.map (fun x => (x, 8)),
      Part s q := by
    intro s mem
    rcases inside s mem with ⟨y, one, rfl, _⟩ | ⟨i, lt, rfl⟩
    · rcases List.mem_cons.mp one with rfl | one
      · exact ⟨_, .head _, .refl⟩
      · exact ⟨(y, 8), by simp [one], .refl⟩
    · exact ⟨(b, 8 * n), by simp, part_slice (by omega)⟩
  have keep (y : Word) (mem : y ∈ rest) : readLE heap' y 8 = readLE heap y 8 := by
    refine read_copied (changes_copy writes fun s inS => ?_)
    rcases inside s inS with ⟨z, one, rfl, out⟩ | ⟨i, lt, rfl⟩
    · exact site.apart_links one (List.mem_cons_of_mem _ (mine y mem)) fun eq => out (eq ▸ mem)
    · exact ((site.off (List.mem_cons_of_mem _ (mine y mem))).mono_right
        (part_slice (by omega))).symm
  have same' : Frozen p heap heap' := by
    refine changes_frozen writes fun s mem => ?_
    rcases inside s mem with ⟨z, one, rfl, _⟩ | ⟨i, lt, rfl⟩
    · exact (site.own one).write
    · exact site.array.write.field (8 * i) 8 (by omega)
  refine ⟨?_, row, ?_, first, (same 2 (by decide)).trans u2, (same 6 (by decide)).trans u6,
    (same 8 (by decide)).trans u8, (same 9 (by decide)).trans u9, (same 17 (by decide)).trans u17,
    (same 18 (by decide)).trans u18, (same 19 (by decide)).trans u19, fun j mem => ?_, ?_,
    changes.trans (changes_parts writes parts), later.frozen same'⟩
  · refine (perm.append_right _).trans (.trans ?_ perm0)
    exact List.perm_middle.symm
  · cases rest with
    | nil => exact .inl ⟨rfl, v13⟩
    | cons y rest =>
      refine .inr ⟨y, rest, rfl, v13, old.2.same fun z mem => keep z mem⟩
  · refine (same j ?_).trans (kept j mem)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    omega
  · refine copy_keep frame writes fun s mem => ?_
    have part : Part (r 2 - 64#64, 64) (r 2 - 4160#64, 4160) := by region
    rcases inside s mem with ⟨z, one, rfl, _⟩ | ⟨i, lt, rfl⟩
    · exact ((site.high one).mono part).symm
    · exact (((site.gap (b, 8 * n) (by simp [tableParts])).mono part).mono_right
        (part_slice (by omega))).symm

/-- The next node or the end of the loop. -/
private abbrev Onward (p : Permissions) (h b : Word) (n : Nat) (ks : List Word)
    (name : Word → Hash256) (r : Nat → Word) (m : Memory) (cell : Word) (rest : List Word)
    (t : State) : Prop :=
  t.pc = (if rest = [] then coreRV64HeaderRehashBase + 130#64
    else coreRV64HeaderRehashBase + 94#64) ∧
  ∃ done, Rehashing p h b n ks name r m cell done rest t.regs t.mem

private theorem onward (live : ∀ y ∈ rest, y ≠ 0#64) :
    (if rest.headD 0#64 = 0#64 then coreRV64HeaderRehashBase + 130#64
      else coreRV64HeaderRehashBase + 94#64) =
    if rest = [] then coreRV64HeaderRehashBase + 130#64
      else coreRV64HeaderRehashBase + 94#64 := by
  cases rest with
  | nil => rfl
  | cons y rest =>
    exact (ite_eq_right (live y (.head _))).trans (ite_eq_right (List.cons_ne_nil _ _)).symm

set_option maxRecDepth 65536 in
/-- The bucket of the node is empty. The node becomes the first one of the list. -/
private theorem step_empty (site : GrowSite p h b n ks name r m)
    (now : Rehashing p h b n ks name r m cell done (x :: rest) u heap)
    (empty : bucketWord heap b (bucketOf n (name x)) = 0#64)
    (kept : Keeps [2, 3, 4, 6, 8, 9, 11, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27] v u)
    (v12 : v 12 = BitVec.ofNat 64 (bucketOf n (name x))) (v13 : v 13 = rest.headD 0#64)
    (v14 : v 14 = x) (v15 : v 15 = b + BitVec.ofNat 64 (8 * bucketOf n (name x))) :
    Leads p lib ⟨coreRV64HeaderRehashBase + 182#64, v, heap⟩
      (Onward p h b n ks name r m cell rest) := by
  have code := (site.code.frozen now.later) .headerRehash
  have u8 := now.u8
  have u17 := now.u17
  have u18 := now.u18
  have row := now.row
  have lt (y : Word) : bucketOf n (name y) < n := Nat.mod_lt _ site.some
  have memL : h + 16#64 ∈ (h + 16#64) :: ks := .head _
  have memX : x ∈ (h + 16#64) :: ks := now.old (by simp)
  have place1 := site.place (lt x)
  have next := site.own memX
  have front := site.own memL
  have offX := site.away memX (lt x)
  have offL := site.away memL (lt x)
  have new := now.new site
  have once := now.once site
  have offLX := site.apart_links memL memX fun eq => new (eq ▸ .head _)
  have goes := onward fun y mem => site.live (List.mem_cons_of_mem _
    (now.perm.subset (List.mem_append_right _ (List.mem_cons_of_mem _ mem))))
  have head := row.chain
  cases done with
  | nil =>
    have head : readLE heap (h + 16#64) 8 = 0#64 := head
    rv_run code 94 130
    rv_run code 94 130
    refine .done ⟨goes, [x], moved site now
      (S := [(x, 8), (h + 16#64, 8), (b + BitVec.ofNat 64 (8 * bucketOf n (name x)), 8)])
      (changes_store (changes_store (changes_store .refl .refl (.head _) _) .refl (by simp) _)
        .refl (by simp) _) ?_ (.refl _) ?_ v13 ?_ ?_⟩
    · intro s inside
      rcases (by simpa using inside : _ ∨ _ ∨ _) with rfl | rfl | rfl
      · exact .inl ⟨x, memX, rfl, now.out site (by simp)⟩
      · exact .inl ⟨_, memL, rfl, now.out site (.head _)⟩
      · exact .inr ⟨_, lt x, rfl⟩
    · refine row.front (by simp) (by simp) (by simpa using site.live memL) empty ?_ ?_ (by simp)
        ?_ (by simp) fun i lt' ne _ => ?_
      · rv_fact
      · rv_fact
      · simp only [bucketWord]
        rv_fact
        simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
      · have gap1 := site.between ne lt' (lt x)
        have gap2 := site.away memX lt'
        have gap3 := site.away memL lt'
        simp only [bucketWord]
        rv_fact
    · intro y at_
      obtain rfl : x = y := by simpa using at_
      rfl
    · simp only
      rv_keeps
  | cons y ys =>
    have head : readLE heap (h + 16#64) 8 = y := head.1
    have memY := now.old (y := y) (by simp)
    have some := site.live memY
    have place2 := site.place (lt y)
    have index := shift_three (bucketOf n (name y))
    have sum : BitVec.ofNat 64 (8 * bucketOf n (name y)) + b =
        b + BitVec.ofNat 64 (8 * bucketOf n (name y)) := BitVec.add_comm ..
    have u11 := now.first y rfl
    have lead := row.leader (a := y) rfl
    have differ : bucketOf n (name y) ≠ bucketOf n (name x) := fun eq =>
      site.live memL (lead.symm.trans ((congrArg _ eq).trans empty))
    have other := site.between differ (lt y) (lt x)
    have offX2 := site.away memX (lt y)
    have offL2 := site.away memL (lt y)
    rv_run code 94 130
    refine leads_branch (fun no => absurd no some) fun _ => ?_
    rv_run code 94 200
    rw [index, sum]
    rv_run code 94 130
    refine .done ⟨goes, x :: y :: ys, moved site now
      (S := [(x, 8), (h + 16#64, 8), (b + BitVec.ofNat 64 (8 * bucketOf n (name x)), 8),
        (b + BitVec.ofNat 64 (8 * bucketOf n (name y)), 8)])
      (changes_store (changes_store (changes_store (changes_store .refl .refl (.head _) _) .refl
        (by simp) _) .refl (by simp) _) .refl (by simp) _) ?_ (.refl _) ?_ v13 ?_ ?_⟩
    · intro s inside
      rcases (by simpa using inside : _ ∨ _ ∨ _ ∨ _) with rfl | rfl | rfl | rfl
      · exact .inl ⟨x, memX, rfl, now.out site (by simp)⟩
      · exact .inl ⟨_, memL, rfl, now.out site (.head _)⟩
      · exact .inr ⟨_, lt x, rfl⟩
      · exact .inr ⟨_, lt y, rfl⟩
    · refine row.front (fun z _ => lt z) once (fun z at_ => site.live (now.old ?_)) empty ?_ ?_
        (fun z at_ => ?_) ?_ (fun z at_ => ?_) fun i lt' ne one => ?_
      · simp only [List.mem_cons] at at_ ⊢
        tauto
      · rv_fact
      · rv_fact
      · have memZ : z ∈ (h + 16#64) :: ks :=
          now.old (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ at_))
        have gap1 := site.apart_links memX memZ
          (fun eq => new (eq.symm ▸ List.mem_cons_of_mem _ at_))
        have gap2 := site.apart_links memL memZ (fun eq => (List.nodup_cons.mp once).1 (eq ▸ at_))
        have gap3 := site.away memZ (lt x)
        have gap4 := site.away memZ (lt y)
        rv_fact
      · simp only [bucketWord]
        rv_fact
        simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
      · obtain rfl : y = z := by simpa using at_
        simp only [bucketWord]
        rv_fact
        simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
      · have gap1 := site.between ne lt' (lt x)
        have gap2 := site.between (one y rfl) lt' (lt y)
        have gap3 := site.away memX lt'
        have gap4 := site.away memL lt'
        simp only [bucketWord]
        rv_fact
    · intro z at_
      obtain rfl : x = z := by simpa using at_
      rfl
    · simp only
      rv_keeps

set_option maxRecDepth 65536 in
/-- The bucket of the node is not empty. The node becomes the first one of the bucket. -/
private theorem step_used (site : GrowSite p h b n ks name r m)
    (now : Rehashing p h b n ks name r m cell done (x :: rest) u heap)
    (used : bucketWord heap b (bucketOf n (name x)) ≠ 0#64)
    (kept : Keeps [2, 3, 4, 6, 8, 9, 11, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27] v u)
    (v13 : v 13 = rest.headD 0#64) (v14 : v 14 = x)
    (v15 : v 15 = b + BitVec.ofNat 64 (8 * bucketOf n (name x)))
    (v16 : v 16 = bucketWord heap b (bucketOf n (name x))) :
    Leads p lib ⟨coreRV64HeaderRehashBase + 118#64, v, heap⟩
      (Onward p h b n ks name r m cell rest) := by
  have code := (site.code.frozen now.later) .headerRehash
  have row := now.row
  have lt (y : Word) : bucketOf n (name y) < n := Nat.mod_lt _ site.some
  have at_ := row.word_mem used (lt x)
  obtain ⟨a, e⟩ : ∃ a, readLE heap (b + BitVec.ofNat 64 (8 * bucketOf n (name x))) 8 = a :=
    ⟨_, rfl⟩
  simp only [bucketWord] at at_ used v16
  rw [e] at at_ used v16
  have in_ : a ∈ (h + 16#64) :: x :: done := by
    simp only [List.mem_cons] at at_ ⊢
    tauto
  have memA := now.old in_
  have memX : x ∈ (h + 16#64) :: ks := now.old (by simp)
  have place1 := site.place (lt x)
  have next := site.own memX
  have front := site.own memA
  have offX := site.away memX (lt x)
  have offA := site.away memA (lt x)
  have new := now.new site
  have once := now.once site
  have offAX := site.apart_links memA memX fun eq => new (eq ▸ at_)
  have goes := onward fun y mem => site.live (List.mem_cons_of_mem _
    (now.perm.subset (List.mem_append_right _ (List.mem_cons_of_mem _ mem))))
  have olds (z : Word) (mem : z ∈ (h + 16#64) :: done) : z ∈ (h + 16#64) :: ks := by
    refine now.old ?_
    simp only [List.mem_cons] at mem ⊢
    tauto
  rv_run code 94 130
  have words (i : Nat) (lt' : i < n) : bucketWord
      (storeLE 8 (storeLE 8 heap x (readLE heap a 8)) a x) b i = bucketWord heap b i := by
    have gap1 := site.away memX lt'
    have gap2 := site.away memA lt'
    simp only [bucketWord]
    rv_fact
  obtain ⟨done', perm, row'⟩ := row.into (x := x)
    (heap := storeLE 8 (storeLE 8 heap x (readLE heap a 8)) a x) (fun z _ => lt z) once
    (by simp only [bucketWord]; rw [e]; exact used) (lt x)
    (by simp only [bucketWord]; rw [e]; rv_fact) (by simp only [bucketWord]; rw [e]; rv_fact)
    (fun z at_ ne => by
      simp only [bucketWord] at ne
      rw [e] at ne
      have gap1 := site.apart_links memX (olds z at_) fun eq => new (eq ▸ at_)
      have gap2 := site.apart_links memA (olds z at_) ne.symm
      rv_fact)
    words
  refine .done ⟨goes, done', moved site now (S := [(x, 8), (a, 8)])
    (changes_store (changes_store .refl .refl (.head _) _) .refl (by simp) _)
    ?_ perm row' v13 ?_ ?_⟩
  · intro s inside
    rcases (by simpa using inside : _ ∨ _) with rfl | rfl
    · exact .inl ⟨x, memX, rfl, now.out site (by simp)⟩
    · exact .inl ⟨_, memA, rfl, now.out site in_⟩
  · intro z top
    obtain ⟨y, one, same⟩ := row.led once (site.live (.head _)) (lt z)
      ((words _ (lt z)).symm.trans (row'.leader top))
    exact ((kept 11 (by decide)).trans (now.first y one)).trans (congrArg _ same)
  · simp only
    rv_keeps

set_option maxRecDepth 65536 in
/-- One node. -/
private theorem step (site : GrowSite p h b n ks name r m)
    (now : Rehashing p h b n ks name r m cell done (x :: rest) u heap) :
    Leads p lib ⟨coreRV64HeaderRehashBase + 94#64, u, heap⟩
      (Onward p h b n ks name r m cell rest) := by
  have code := (site.code.frozen now.later) .headerRehash
  have u9 := now.u9
  have u18 := now.u18
  obtain ⟨u13, chain⟩ : u 13 = x ∧ Chained heap x rest := by
    rcases now.rest with ⟨no, _⟩ | ⟨y, ys, eq, u13, chain⟩
    · exact absurd no (List.cons_ne_nil _ _)
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact ⟨u13, chain⟩
  have node := (site.nodes x (now.perm.subset (by simp))).frozen now.later
  have next := node.next
  have ⟨tail, tailFixed⟩ := node.tail
  have value := node.code
  have place := site.place (i := bucketOf n (name x)) (Nat.mod_lt _ site.some)
  have link : readLE heap x 8 = rest.headD 0#64 := by
    cases rest with
    | nil => exact chain
    | cons y rest => exact chain.1
  have index := shift_three (bucketOf n (name x))
  have sum : BitVec.ofNat 64 (8 * bucketOf n (name x)) + b =
      b + BitVec.ofNat 64 (8 * bucketOf n (name x)) := BitVec.add_comm ..
  rv_run code 104
  rw [bucket_word site.some site.few]
  rv_run code 110
  rw [index, sum]
  rv_run code 182 118
  exact leads_branch
    (fun empty => step_empty site now empty (by rv_keeps) rfl rfl rfl rfl)
    fun used => step_used site now used (by rv_keeps) rfl rfl rfl rfl

/-- The loop moves all nodes that are left. -/
theorem leads_headerMove (site : GrowSite p h b n ks name r m)
    (now : Rehashing p h b n ks name r m cell done rest u heap) :
    Leads p lib ⟨if rest = [] then coreRV64HeaderRehashBase + 130#64
        else coreRV64HeaderRehashBase + 94#64, u, heap⟩ fun t =>
      t.pc = coreRV64HeaderRehashBase + 130#64 ∧
      ∃ ks', Rehashing p h b n ks name r m cell ks' [] t.regs t.mem := by
  induction rest generalizing done u heap with
  | nil => exact .done ⟨rfl, done, now⟩
  | cons x rest ih =>
    refine (step site now).bind fun ⟨pc, v, out⟩ ⟨at_, done', now'⟩ => ?_
    obtain rfl := at_
    exact ih now'

end BtcLean.Impl.ISA.RV64.Chain
