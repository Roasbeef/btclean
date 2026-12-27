import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.Bucket
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.Bucketed
import BtcLean.Impl.ISA.RV64.Chain.Since

/-!
  # The list and the array of a hash table in memory

  The word at `l` leads to the list of all nodes. The array at `b` has a word for
  each of the `n` buckets.

  Checked claims:
  * `RowAt.word`: the word of a bucket leads to its nodes.
  * `RowAt.bucket`: the nodes of a bucket stand next to each other.
  * `RowAt.front`: a new node for an empty bucket becomes the first node.
  * `RowAt.into`: a new node for another bucket becomes the first one of the bucket.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The word of bucket `i` in the array at `b`. -/
abbrev bucketWord (m : Memory) (b : Word) (i : Nat) : Word :=
  readLE m (b + BitVec.ofNat 64 (8 * i)) 8

/-- The list and the array of the nodes `ks`. A node `x` belongs to the bucket `slot x`. -/
structure RowAt (m : Memory) (b l : Word) (n : Nat) (slot : Word → Nat) (ks : List Word) :
    Prop where
  /-- The list. -/
  chain : Chained m l ks
  /-- The groups of the buckets, and the words of the empty buckets. -/
  groups : ∃ gs : Groups, ks = gs.nodes ∧ gs.used.Nodup ∧ Bucketed (bucketWord m b) slot l gs ∧
    ∀ i < n, i ∉ gs.used → bucketWord m b i = 0#64

variable {m heap : Memory} {b l x a : Word} {n i : Nat} {slot : Word → Nat} {ks : List Word}

private theorem used_lt {gs : Groups} (placed : Bucketed (bucketWord m b) slot l gs)
    (inside : ∀ y ∈ gs.nodes, slot y < n) (mem : i ∈ gs.used) : i < n := by
  obtain ⟨⟨j, g⟩, within, rfl⟩ := List.mem_map.mp mem
  obtain ⟨hs, fs, rfl⟩ := List.append_of_mem within
  obtain ⟨_, some, all⟩ := placed.first
  obtain ⟨y, g, rfl⟩ := List.exists_cons_of_ne_nil some
  rw [← all y (.head _)]
  exact inside y (by simp [Groups.nodes])

/-- The nodes of the bucket `i`. -/
theorem RowAt.bucket (row : RowAt m b l n slot ks) (lt : i < n) : Bucket m b l slot ks i := by
  obtain ⟨gs, rfl, nodup, placed, empty⟩ := row.groups
  by_cases mem : i ∈ gs.used
  · obtain ⟨⟨j, g⟩, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨hs, fs, rfl⟩ := List.append_of_mem inside
    obtain ⟨first, some, all⟩ := placed.first
    refine ⟨Groups.nodes hs, g, Groups.nodes fs, by simp [Groups.nodes], all, ?_, ?_⟩
    · have placed1 : ∀ e ∈ hs ++ fs, ∀ x ∈ e.2, slot x = e.1 := fun e mem =>
        placed.all e (by simp only [List.mem_append, List.mem_cons] at mem ⊢; tauto)
      intro x mem' eq
      rw [Groups.nodes, Groups.nodes, ← List.flatMap_append] at mem'
      obtain ⟨e, inside, mine⟩ := List.mem_flatMap.mp mem'
      have : e.1 ∈ (hs ++ fs).map Prod.fst := List.mem_map_of_mem inside
      rw [← placed1 e inside x mine, eq] at this
      rw [Groups.used, List.map_append, List.map_cons] at nodup
      rw [List.map_append] at this
      exact (List.nodup_middle.mp nodup).notMem this
    · rw [ite_eq_right some]
      exact first
  · refine ⟨gs.nodes, [], [], by simp, by simp, fun x mem' eq => mem ?_, ?_⟩
    · rw [List.append_nil] at mem'
      exact eq ▸ placed.mem mem'
    · rw [ite_eq_left rfl]
      exact empty i lt mem

/-- The row survives if its pointers and its array do. -/
theorem RowAt.copied (row : RowAt m b l n slot ks) (first : Copy m heap l l 8)
    (copy : ∀ x ∈ ks, Copy m heap x x 8) (array : Copy m heap b b (8 * n))
    (inside : ∀ y ∈ ks, slot y < n) : RowAt heap b l n slot ks := by
  have same (i : Nat) (lt : i < n) : bucketWord heap b i = bucketWord m b i :=
    read_copied (copy_slice array (by omega))
  obtain ⟨gs, rfl, once, placed, none⟩ := row.groups
  exact ⟨row.chain.copied first copy, gs, rfl, once,
    placed.congr fun i mem => same i (used_lt placed inside mem),
    fun i lt out => (same i lt).trans (none i lt out)⟩

/-- The list is empty before the first node. -/
theorem RowAt.nil (first : readLE m l 8 = 0#64) (empty : ∀ i < n, bucketWord m b i = 0#64) :
    RowAt m b l n slot [] :=
  ⟨first, [], rfl, List.nodup_nil, trivial, fun i lt _ => empty i lt⟩

/-- The word of a bucket that is not empty is an address in the list. -/
theorem RowAt.word (row : RowAt m b l n slot ks) (some : bucketWord m b i ≠ 0#64) (lt : i < n) :
    ∃ (hs fs : Groups) (g : List Word), ks = Groups.nodes (hs ++ (i, g) :: fs) ∧
      (Groups.used (hs ++ (i, g) :: fs)).Nodup ∧
      Bucketed (bucketWord m b) slot l (hs ++ (i, g) :: fs) ∧
      ∀ j < n, j ∉ Groups.used (hs ++ (i, g) :: fs) → bucketWord m b j = 0#64 := by
  obtain ⟨gs, rfl, nodup, placed, empty⟩ := row.groups
  have mem : i ∈ gs.used := Classical.byContradiction fun out => some (empty i lt out)
  obtain ⟨⟨j, g⟩, inside, rfl⟩ := List.mem_map.mp mem
  obtain ⟨hs, fs, rfl⟩ := List.append_of_mem inside
  exact ⟨hs, fs, g, rfl, nodup, placed, empty⟩

/-- That address is a node or the word in front of the first node. -/
theorem RowAt.word_mem (row : RowAt m b l n slot ks) (some : bucketWord m b i ≠ 0#64)
    (lt : i < n) : bucketWord m b i ∈ l :: ks := by
  obtain ⟨hs, fs, g, rfl, _, placed, _⟩ := row.word some lt
  rw [placed.first.1]
  rcases List.eq_nil_or_concat (Groups.nodes hs) with no | ⟨zs, z, eq⟩
  · rw [no]
    exact .head _
  · refine List.mem_cons_of_mem _ ?_
    rw [Groups.nodes, List.flatMap_append, ← Groups.nodes, eq]
    simp

/-- The bucket of the first node leads to the word in front of it. -/
theorem RowAt.leader (row : RowAt m b l n slot ks) (first : a ∈ ks.head?) :
    bucketWord m b (slot a) = l := by
  obtain ⟨gs, rfl, _, placed, _⟩ := row.groups
  cases gs with
  | nil => simp [Groups.nodes] at first
  | cons e gs =>
    obtain ⟨i, g⟩ := e
    obtain ⟨value, some, all⟩ := Bucketed.first (hs := []) placed
    obtain ⟨y, g, rfl⟩ := List.exists_cons_of_ne_nil some
    obtain rfl : y = a := by simpa [Groups.nodes] using first
    rw [all y (.head _)]
    exact value

/-- Only the bucket of the first node leads to the word in front of it. -/
theorem RowAt.led (row : RowAt m b l n slot ks) (nodup : (l :: ks).Nodup) (nonzero : l ≠ 0#64)
    (lt : i < n) (here : bucketWord m b i = l) : ∃ y ∈ ks.head?, slot y = i := by
  obtain ⟨hs, fs, g, rfl, _, placed, _⟩ := row.word (here.trans_ne nonzero) lt
  obtain ⟨value, some, all⟩ := placed.first
  obtain ⟨y, g, rfl⟩ := List.exists_cons_of_ne_nil some
  have order : Groups.nodes (hs ++ (i, y :: g) :: fs) =
      Groups.nodes hs ++ y :: (g ++ Groups.nodes fs) := by simp [Groups.nodes]
  rw [order] at nodup ⊢
  rcases List.eq_nil_or_concat (Groups.nodes hs) with no | ⟨zs, z, eq⟩
  · rw [no]
    exact ⟨y, rfl, all y (.head _)⟩
  · rw [eq] at nodup value
    rw [here] at value
    exact absurd (by rw [value]; simp) (List.nodup_cons.mp nodup).1

/-- A new node for an empty bucket becomes the first node. -/
theorem RowAt.front (row : RowAt m b l n slot ks) (inside : ∀ y ∈ ks, slot y < n)
    (nodup : (l :: ks).Nodup) (nonzero : ∀ y ∈ l :: ks, y ≠ 0#64)
    (empty : bucketWord m b (slot x) = 0#64)
    (link : readLE heap x 8 = readLE m l 8) (first : readLE heap l 8 = x)
    (keep : ∀ y ∈ ks, readLE heap y 8 = readLE m y 8)
    (here : bucketWord heap b (slot x) = l) (head : ∀ y ∈ ks.head?, bucketWord heap b (slot y) = x)
    (same : ∀ i < n, i ≠ slot x → (∀ y ∈ ks.head?, i ≠ slot y) →
      bucketWord heap b i = bucketWord m b i) : RowAt heap b l n slot (x :: ks) := by
  refine ⟨Chained.insert (xs := []) row.chain nodup link first fun y mem ne => ?_, ?_⟩
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact absurd rfl ne
    · exact keep y mem
  obtain ⟨gs, rfl, once, placed, none⟩ := row.groups
  have new : slot x ∉ gs.used := by
    intro mem
    obtain ⟨⟨j, g⟩, within, eq⟩ := List.mem_map.mp mem
    obtain ⟨hs, fs, rfl⟩ := List.append_of_mem within
    have value := placed.first.1
    rw [show j = slot x from eq, empty] at value
    refine nonzero _ ?_ value.symm
    rcases List.eq_nil_or_concat (Groups.nodes hs) with no | ⟨zs, z, eq⟩
    · rw [no]
      exact .head _
    · rw [eq]
      refine List.mem_cons_of_mem _ ?_
      rw [Groups.nodes, List.flatMap_append, ← Groups.nodes, eq]
      simp
  have top : ∀ i ∈ gs.used.head?, ∃ y ∈ gs.nodes.head?, slot y = i := by
    cases gs with
    | nil => simp [Groups.used]
    | cons e gs =>
      obtain ⟨i, g⟩ := e
      obtain ⟨_, some, all, _⟩ := placed
      obtain ⟨y, g, rfl⟩ := List.exists_cons_of_ne_nil some
      intro j mem
      obtain rfl : i = j := by simpa [Groups.used] using mem
      exact ⟨y, by simp [Groups.nodes], all y (.head _)⟩
  have top' : ∀ y ∈ gs.nodes.head?, slot y ∈ gs.used.head? := by
    cases gs with
    | nil => simp [Groups.nodes]
    | cons e gs =>
      obtain ⟨i, g⟩ := e
      obtain ⟨_, some, all, _⟩ := placed
      obtain ⟨y, g, rfl⟩ := List.exists_cons_of_ne_nil some
      intro z mem
      obtain rfl : y = z := by simpa [Groups.nodes] using mem
      simpa [Groups.used] using (all y (.head _)).symm
  refine ⟨(slot x, [x]) :: gs, rfl, List.nodup_cons.mpr ⟨new, once⟩,
    placed.front once new here (fun i mem => ?_) (fun i mem => ?_), fun i lt out => ?_⟩
  · obtain ⟨y, within, rfl⟩ := top i mem
    exact head y within
  · have mem' := List.mem_of_mem_tail mem
    refine same i (used_lt placed inside mem') (fun eq => new (eq ▸ mem')) fun y inside eq => ?_
    have := top' y inside
    cases e : gs.used with
    | nil => simp [e] at mem
    | cons j js =>
      rw [e] at once mem this
      obtain rfl : j = slot y := by simpa using this
      exact (List.nodup_cons.mp once).1 (eq ▸ mem)
  · have out : i ≠ slot x ∧ i ∉ gs.used := by simpa [Groups.used] using out
    refine (same i lt out.1 fun y inside eq => out.2 ?_).trans (none i lt out.2)
    exact eq ▸ List.mem_of_mem_head? (top' y inside)

/-- A new node for another bucket becomes the first one of the bucket. -/
theorem RowAt.into (row : RowAt m b l n slot ks) (inside : ∀ y ∈ ks, slot y < n)
    (nodup : (l :: ks).Nodup)
    (some : bucketWord m b (slot x) ≠ 0#64) (lt : slot x < n)
    (link : readLE heap x 8 = readLE m (bucketWord m b (slot x)) 8)
    (here : readLE heap (bucketWord m b (slot x)) 8 = x)
    (keep : ∀ y ∈ l :: ks, y ≠ bucketWord m b (slot x) → readLE heap y 8 = readLE m y 8)
    (same : ∀ i < n, bucketWord heap b i = bucketWord m b i) :
    ∃ ks' : List Word, ks'.Perm (x :: ks) ∧ RowAt heap b l n slot ks' := by
  obtain ⟨hs, fs, g, rfl, once, placed, none⟩ := row.word some lt
  obtain ⟨value, more, all⟩ := placed.first
  have order : Groups.nodes (hs ++ (slot x, g) :: fs) =
      Groups.nodes hs ++ (g ++ Groups.nodes fs) := by simp [Groups.nodes]
  have order' : Groups.nodes (hs ++ (slot x, x :: g) :: fs) =
      Groups.nodes hs ++ x :: (g ++ Groups.nodes fs) := by simp [Groups.nodes]
  have used : Groups.used (hs ++ (slot x, x :: g) :: fs) =
      Groups.used (hs ++ (slot x, g) :: fs) := by simp [Groups.used]
  rw [value] at link here keep
  refine ⟨Groups.nodes (hs ++ (slot x, x :: g) :: fs), ?_, ?_, ?_⟩
  · rw [order, order']
    exact List.perm_middle
  · have chain := row.chain
    rw [order] at chain nodup keep
    rw [order']
    exact chain.insert nodup link here keep
  · refine ⟨_, rfl, used ▸ once, (placed.into more).congr fun i mem => ?_, fun i lt out => ?_⟩
    · exact same i (used_lt placed inside (used ▸ mem))
    · exact (same i lt).trans (none i lt (used ▸ out))

end BtcLean.Impl.ISA.RV64.Chain
