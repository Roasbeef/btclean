import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.LinkSpace

/-!
  # The state while the nodes move to a larger header table on x86-64

  The loop takes the nodes from the old list one after the other. It puts each
  of them in front of the new list or in front of its bucket.

  Checked claims:
  * `Moving.old`, `Moving.once`, `Moving.new`, `Moving.out`: a node is in one part only.
  * `Moving.step`: the state after one node has moved.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic

/-- The nodes `done` are in the new table. The nodes `todo` still have their old links and
`next` is the first of them. The bucket `lead` belongs to the first node of the new list. The
loop started in the memory `m`. -/
structure Moving (p : Permissions) (h b : Word) (n : Nat) (ks : List Word)
    (name : Word → Hash256) (m : Memory) (done todo : List Word) (next lead : Word)
    (heap : Memory) : Prop where
  /-- Every node is in one of the two parts. -/
  perm : (done ++ todo).Perm ks
  /-- The new table. -/
  row : RowAt heap b (h + 16#64) n (fun x => bucketOf n (name x)) done
  /-- The other nodes. -/
  rest : todo = [] ∧ next = 0#64 ∨ ∃ x xs, todo = x :: xs ∧ next = x ∧ Chained heap x xs
  /-- The bucket of the first node. -/
  first : ∀ x ∈ done.head?, lead = BitVec.ofNat 64 (bucketOf n (name x))
  /-- Only links and words of the array have changed. -/
  changes : Changes ((h + 16#64, 8) :: (b, 8 * n) :: ks.map fun x => (x, 8)) m heap
  /-- They are writable. -/
  later : Frozen p m heap

variable {p : Permissions} {h b x next lead lead' : Word} {n : Nat} {ks done done' rest : List Word}
  {name : Word → Hash256} {m heap heap' : Memory} {r : Nat → Word}

/-- The links in the new table are words of the object and of nodes. -/
theorem Moving.old (now : Moving p h b n ks name m done (x :: rest) next lead heap) {y : Word}
    (mem : y ∈ (h + 16#64) :: x :: done) : y ∈ (h + 16#64) :: ks := by
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .head _
  · refine List.mem_cons_of_mem _ (now.perm.subset ?_)
    rcases List.mem_cons.mp mem with rfl | mem
    · simp
    · simp [mem]

private theorem Moving.all (site : LinkSpace p h b n ks r)
    (now : Moving p h b n ks name m done (x :: rest) next lead heap) :
    (((h + 16#64) :: done) ++ x :: rest).Nodup :=
  (now.perm.cons _).nodup_iff.mpr (nodup_parts site.apart)

/-- The words with links in the new table have different addresses. -/
theorem Moving.once (site : LinkSpace p h b n ks r)
    (now : Moving p h b n ks name m done (x :: rest) next lead heap) :
    ((h + 16#64) :: done).Nodup := (List.nodup_append.mp (all site now)).1

/-- The next node is not in the new table. -/
theorem Moving.new (site : LinkSpace p h b n ks r)
    (now : Moving p h b n ks name m done (x :: rest) next lead heap) : x ∉ (h + 16#64) :: done :=
  fun mem => (List.nodup_append.mp (all site now)).2.2 _ mem _ (.head _) rfl

/-- The nodes behind the next one are neither in the new table nor equal to it. -/
theorem Moving.out (site : LinkSpace p h b n ks r)
    (now : Moving p h b n ks name m done (x :: rest) next lead heap) {y : Word}
    (mem : y ∈ (h + 16#64) :: x :: done) : y ∉ rest := by
  obtain ⟨_, second, both⟩ := List.nodup_append.mp (all site now)
  intro within
  rcases (by simpa using mem : y = h + 16#64 ∨ y = x ∨ y ∈ done) with rfl | rfl | mem
  · exact both _ (.head _) _ (List.mem_cons_of_mem _ within) rfl
  · exact (List.nodup_cons.mp second).1 within
  · exact both _ (List.mem_cons_of_mem _ mem) _ (List.mem_cons_of_mem _ within) rfl

/-- The next node and the list behind it. -/
theorem Moving.head (now : Moving p h b n ks name m done (x :: rest) next lead heap) :
    next = x ∧ Chained heap x rest := by
  rcases now.rest with ⟨no, _⟩ | ⟨y, ys, eq, same, chain⟩
  · exact absurd no (List.cons_ne_nil _ _)
  · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact ⟨same, chain⟩

/-- One node has moved. The function wrote the ranges `S`. -/
theorem Moving.step {S : List (Word × Nat)} (site : LinkSpace p h b n ks r)
    (now : Moving p h b n ks name m done (x :: rest) next lead heap)
    (writes : Changes S heap heap')
    (inside : ∀ s ∈ S, (∃ y ∈ (h + 16#64) :: ks, s = (y, 8) ∧ y ∉ rest) ∨
      ∃ i < n, s = (b + BitVec.ofNat 64 (8 * i), 8))
    (perm : done'.Perm (x :: done))
    (row : RowAt heap' b (h + 16#64) n (fun x => bucketOf n (name x)) done')
    (first : ∀ y ∈ done'.head?, lead' = BitVec.ofNat 64 (bucketOf n (name y))) :
    Moving p h b n ks name m done' rest (rest.headD 0#64) lead' heap' := by
  have few := site.few
  have old := now.head.2
  obtain ⟨perm0, _, _, _, changes, later⟩ := now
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
  refine ⟨?_, row, ?_, first, changes.trans (changes_parts writes parts), later.trans same'⟩
  · refine (perm.append_right _).trans (.trans ?_ perm0)
    exact List.perm_middle.symm
  · cases rest with
    | nil => exact .inl ⟨rfl, rfl⟩
    | cons y rest => exact .inr ⟨y, rest, rfl, rfl, old.2.same fun z mem => keep z mem⟩

end BtcLean.Impl.ISA.X86.Chain
