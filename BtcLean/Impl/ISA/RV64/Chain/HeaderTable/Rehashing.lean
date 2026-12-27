import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.GrowSite

/-!
  # The state while the nodes move to a larger header table on RV64

  Checked claims:
  * `Rehashing.old`, `Rehashing.once`, `Rehashing.new`, `Rehashing.out`: a node is in one part only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The nodes `done` are in the new table. The nodes `todo` still have their old links. The
loop started in the memory `m`. -/
structure Rehashing (p : Permissions) (h b : Word) (n : Nat) (ks : List Word)
    (name : Word → Hash256) (r : Nat → Word) (m : Memory) (cell : Word) (done todo : List Word)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- Every node is in one of the two parts. -/
  perm : (done ++ todo).Perm ks
  /-- The new table. -/
  row : RowAt heap b (h + 16#64) n (fun x => bucketOf n (name x)) done
  /-- The other nodes. The register A3 leads to the first one. -/
  rest : todo = [] ∧ u 13 = 0#64 ∨ ∃ x xs, todo = x :: xs ∧ u 13 = x ∧ Chained heap x xs
  /-- The bucket of the first node. -/
  first : ∀ x ∈ done.head?, u 11 = BitVec.ofNat 64 (bucketOf n (name x))
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 64#64
  /-- The end of the object. -/
  u6 : u 6 = h + 48#64
  /-- The object. -/
  u8 : u 8 = h
  /-- The number of buckets. -/
  u9 : u 9 = BitVec.ofNat 64 n
  /-- The word that leads to the first node. -/
  u17 : u 17 = h + 16#64
  /-- The array. -/
  u18 : u 18 = b
  /-- The guard. -/
  u19 : u 19 = cell
  /-- The registers that the function does not use. -/
  kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r
  /-- The frame has not changed. -/
  frame : Copy m heap (r 2 - 64#64) (r 2 - 64#64) 64
  /-- Only links and words of the array have changed. -/
  changes : Changes ((h + 16#64, 8) :: (b, 8 * n) :: ks.map fun x => (x, 8)) m heap
  /-- They are writable. -/
  later : Later p m heap

variable {p : Permissions} {h b cell x : Word} {n : Nat} {ks done rest : List Word}
  {name : Word → Hash256} {m heap : Memory} {r u : Nat → Word}

/-- The links in the new table are words of the object and of nodes. -/
theorem Rehashing.old (now : Rehashing p h b n ks name r m cell done (x :: rest) u heap) {y : Word}
    (mem : y ∈ (h + 16#64) :: x :: done) : y ∈ (h + 16#64) :: ks := by
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .head _
  · refine List.mem_cons_of_mem _ (now.perm.subset ?_)
    rcases List.mem_cons.mp mem with rfl | mem
    · simp
    · simp [mem]

private theorem Rehashing.all (site : GrowSite p h b n ks name r m)
    (now : Rehashing p h b n ks name r m cell done (x :: rest) u heap) :
    (((h + 16#64) :: done) ++ x :: rest).Nodup :=
  (now.perm.cons _).nodup_iff.mpr (nodup_parts site.apart)

/-- The words with links in the new table have different addresses. -/
theorem Rehashing.once (site : GrowSite p h b n ks name r m)
    (now : Rehashing p h b n ks name r m cell done (x :: rest) u heap) :
    ((h + 16#64) :: done).Nodup := (List.nodup_append.mp (all site now)).1

/-- The next node is not in the new table. -/
theorem Rehashing.new (site : GrowSite p h b n ks name r m)
    (now : Rehashing p h b n ks name r m cell done (x :: rest) u heap) :
    x ∉ (h + 16#64) :: done :=
  fun mem => (List.nodup_append.mp (all site now)).2.2 _ mem _ (.head _) rfl

/-- The nodes behind the next one are neither in the new table nor equal to it. -/
theorem Rehashing.out (site : GrowSite p h b n ks name r m)
    (now : Rehashing p h b n ks name r m cell done (x :: rest) u heap) {y : Word}
    (mem : y ∈ (h + 16#64) :: x :: done) : y ∉ rest := by
  obtain ⟨_, second, both⟩ := List.nodup_append.mp (all site now)
  intro within
  rcases (by simpa using mem : y = h + 16#64 ∨ y = x ∨ y ∈ done) with rfl | rfl | mem
  · exact both _ (.head _) _ (List.mem_cons_of_mem _ within) rfl
  · exact (List.nodup_cons.mp second).1 within
  · exact both _ (List.mem_cons_of_mem _ mem) _ (List.mem_cons_of_mem _ within) rfl

end BtcLean.Impl.ISA.RV64.Chain
