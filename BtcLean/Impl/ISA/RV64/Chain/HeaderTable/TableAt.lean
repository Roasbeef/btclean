import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.NodeAt
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.RowAt

/-!
  # The hash table of all headers in memory

  The table consists of an object of 56 bytes, an array with one word for each
  bucket and the nodes. Every node has 200 bytes. A table without any
  node uses a word of the object as its only bucket.

  Checked claims:
  * `TableAt.since`, `TableAt.stepped`: the table survives a step that changes other
    memory in use or the state of the growth policy.
  * `TableAt.linked`: the same if the step also changes the index entries in the nodes.
  * `TableAt.few`: the number of buckets has a bound.
  * `TableAt.replaced`: the parts of the table stay apart with another array.
  * `TableAt.front`: the pointers of the list belong to the object and the nodes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The number of the bucket for a block hash. -/
def bucketOf (n : Nat) (k : Hash256) : Nat := (hashCode k).toNat % n

/-- The memory of a table with the object at `h`, the array at `b` for `n` buckets and
the nodes `ks`. -/
def tableParts (h b : Word) (n : Nat) (ks : List Word) : List (Word × Nat) :=
  (h, 48) :: (b, 8 * n) :: ks.map fun x => (x, 200)

/-- The bytes of the table that the program changes when it adds nodes. -/
def linkParts (h b : Word) (n : Nat) (ks : List Word) : List (Word × Nat) :=
  (h, 48) :: (b, 8 * n) :: ks.map fun x => (x, 8)

/-- The table at `h`. The nodes `ks` hold the block hashes `name`. -/
structure TableAt (p : Permissions) {ok : Word → Prop} (H : Heap ok) (h b : Word) (n : Nat)
    (ks : List Word) (name : Word → Hash256) (m : Memory) : Prop where
  /-- The program may use the object. -/
  object : Owned p.readable p.writable 8 (h, 56)
  /-- The object is in use. -/
  taken : H.Owned m h 56
  /-- The program may use the array. -/
  array : Owned p.readable p.writable 8 (b, 8 * n)
  /-- The array is part of the object, or a block apart from it. -/
  held : b = h + 48#64 ∧ n = 1 ∨ H.block m b (8 * n) ∧ Apart (h, 56) (b, 8 * n)
  /-- The address of the array. -/
  start : readLE m h 8 = b
  /-- The number of buckets. -/
  count : readLE m (h + 8#64) 8 = BitVec.ofNat 64 n
  /-- There is a bucket. -/
  some : 0 < n
  /-- The number of buckets has a bound that grows with the number of nodes. -/
  dense : n ≤ 4 * ks.length + 32
  /-- The number of nodes. -/
  size : readLE m (h + 24#64) 8 = BitVec.ofNat 64 ks.length
  /-- The number of nodes has a bound. -/
  small : ks.length < 2 ^ 22
  /-- The highest number of nodes for each bucket is one, a number of 32 bits in binary
  floating point. -/
  factor : readLE m (h + 32#64) 4 = 1065353216#64
  /-- The list and the buckets. -/
  row : RowAt m b (h + 16#64) n (fun x => bucketOf n (name x)) ks
  /-- The nodes. -/
  nodes : ∀ x ∈ ks, NodeAt p x (name x) m
  /-- Each node is in use. -/
  live : ∀ x ∈ ks, H.Owned m x 200
  /-- The parts do not overlap. -/
  apart : (tableParts h b n ks).Pairwise Apart
  /-- The block hashes are different. -/
  distinct : (ks.map name).Nodup

variable {p : Permissions} {ok : Word → Prop} {H : Heap ok} {h b : Word} {n : Nat}
  {ks xs ys : List Word} {name : Word → Hash256} {m : Memory}

/-- The number of buckets has a bound. -/
theorem TableAt.few (table : TableAt p H h b n ks name m) : n ≤ 2 ^ 25 := by
  have := table.dense
  have := table.small
  omega

/-- The word that leads to the nodes `ys` belongs to the object or to a node. -/
theorem TableAt.front (table : TableAt p H h b n ks name m) (order : ks = xs ++ ys) :
    Owned p.readable p.writable 8 (xs.getLastD (h + 16#64), 8) ∧
      ∃ q ∈ tableParts h b n ks, Part (xs.getLastD (h + 16#64), 8) q := by
  have object := table.object
  rcases List.eq_nil_or_concat xs with rfl | ⟨zs, z, rfl⟩
  · exact ⟨by rw [List.getLastD_nil]; region, (h, 48), .head _, by rw [List.getLastD_nil]; region⟩
  · have mem : z ∈ ks := by simp [order]
    have same : (zs.concat z).getLastD (h + 16#64) = z := by simp
    rw [same]
    exact ⟨(table.nodes z mem).next, (z, 200), by simp [tableParts, mem], by region⟩

/-- Ranges that are apart have different starts. -/
theorem apart_ne {a c : Word} {j k : Nat} (gap : Apart (a, j) (c, k)) (one : 0 < j) (two : 0 < k) :
    a ≠ c := by
  rintro rfl
  refine gap a ?_ ?_ <;> simpa [Hits] using ‹_›

/-- A part of a range in use is in use. -/
theorem used_part {a c : Word} {k j : Nat} (own : H.Owned m a k)
    (part : Part (c, j) (a, k)) : H.Owned m c j :=
  fun _ lt => own.hit (r := (a, k)) (part _ (hits_offset lt))

/-- Every part of the table is in use. -/
theorem TableAt.used (table : TableAt p H h b n ks name m) :
    ∀ q ∈ tableParts h b n ks, H.Owned m q.1 q.2 := by
  intro q mem
  simp only [tableParts, List.mem_cons, List.mem_map] at mem
  rcases mem with rfl | rfl | ⟨x, mem, rfl⟩
  · exact used_part table.taken (by region)
  · rcases table.held with ⟨rfl, rfl⟩ | ⟨live, _⟩
    · exact used_part table.taken (show Part (h + 48#64, 8) (h, 56) by region)
    · exact H.inside _ _ _ live
  · exact table.live x mem

/-- The parts of the table stay apart with another array. -/
theorem TableAt.replaced (table : TableAt p H h b n ks name m) {c : Word} {k : Nat}
    (gap : ∀ q ∈ tableParts h b n ks, Apart (c, 8 * k) q) :
    (tableParts h c k ks).Pairwise Apart := by
  obtain ⟨first, _, rest⟩ := by
    simpa only [tableParts, List.pairwise_cons] using table.apart
  simp only [tableParts, List.pairwise_cons]
  refine ⟨fun q mem => ?_, fun q mem => gap q ?_, rest⟩
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact (gap (h, 48) (by simp [tableParts])).symm
    · exact first q (List.mem_cons_of_mem _ mem)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)

/-- The table survives a step that changes other memory in use or the state of the growth
policy, the last word of the object. The step may change the index entries in the nodes. -/
theorem TableAt.linked {S : List (Word × Nat)} {c : Nat} {heap : Memory}
    (table : TableAt p H h b n ks name m) (step : Since H [] S c m heap) (same : Frozen p m heap)
    (host : ¬p.readable 0#64)
    (gap : ∀ s ∈ S, Part s (h + 40#64, 8) ∨ ∀ q ∈ linkParts h b n ks, Apart s q) :
    TableAt p H h b n ks name heap := by
  have first := (List.pairwise_cons.mp table.apart).1
  have state : Part (h + 40#64, 8) (h, 48) := by region
  have object : Copy m heap h h 40 :=
    step.copy (used_part table.taken (show Part (h, 40) (h, 56) by region)) fun s inside => by
      rcases gap s inside with part | gap
      · exact Apart.mono (show Apart (h + 40#64, 8) (h, 40) by region) part
      · exact (gap (h, 48) (.head _)).mono_right (by region)
  have array : Copy m heap b b (8 * n) :=
    step.copy (table.used (b, 8 * n) (.tail _ (.head _))) fun s inside => by
      rcases gap s inside with part | gap
      · exact (first (b, 8 * n) (.head _)).mono (part.trans state)
      · exact gap (b, 8 * n) (.tail _ (.head _))
  have node (x : Word) (mem : x ∈ ks) : Copy m heap x x 8 :=
    step.copy (used_part (table.live x mem) (show Part (x, 8) (x, 200) by region))
      fun s inside => by
        rcases gap s inside with part | gap
        · exact ((first (x, 200) (by simp [mem])).mono (part.trans state)).mono_right (by region)
        · exact gap (x, 8) (by simp [linkParts, mem])
  have nonzero {a : Word} {k : Nat} (own : Owned p.readable p.writable 8 (a, k))
      (pos : 0 < k) : a ≠ 0#64 := by
    rintro rfl
    exact host (own.read.2 0 pos)
  have pos : 0 < 8 * n := by
    have := table.some
    omega
  refine { table with
    taken := step.owned table.taken
    held := table.held.imp_right fun ⟨live, gap⟩ =>
      ⟨step.blocks _ _ pos (nonzero table.array pos) live (by simp), gap⟩
    start := by rw [show readLE heap h 8 = readLE m h 8 by rv_fact]; exact table.start
    count := by
      rw [show readLE heap (h + 8#64) 8 = readLE m (h + 8#64) 8 by rv_fact]; exact table.count
    size := by
      rw [show readLE heap (h + 24#64) 8 = readLE m (h + 24#64) 8 by rv_fact]; exact table.size
    factor := by
      rw [show readLE heap (h + 32#64) 4 = readLE m (h + 32#64) 4 by rv_fact]; exact table.factor
    row := table.row.copied ?_ node array
      fun x _ => Nat.mod_lt _ table.some
    nodes := fun x mem => (table.nodes x mem).frozen same
    live := fun x mem => step.owned (table.live x mem) }
  exact copy_slice (o := 16) object (by decide)

/-- The table survives a step that changes memory outside the table or the state of the growth
policy. -/
theorem TableAt.stepped {S : List (Word × Nat)} {c : Nat} {heap : Memory}
    (table : TableAt p H h b n ks name m) (step : Since H [] S c m heap) (same : Frozen p m heap)
    (host : ¬p.readable 0#64)
    (gap : ∀ s ∈ S, Part s (h + 40#64, 8) ∨ ∀ q ∈ tableParts h b n ks, Apart s q) :
    TableAt p H h b n ks name heap := by
  refine table.linked step same host fun s mem => (gap s mem).imp_right fun gap q inside => ?_
  simp only [linkParts, List.mem_cons, List.mem_map] at inside
  rcases inside with rfl | rfl | ⟨x, inside, rfl⟩
  · exact gap _ (.head _)
  · exact gap _ (.tail _ (.head _))
  · exact (gap (x, 200) (by simp [tableParts, inside])).mono_right (by region)

/-- The table survives a step that changes other memory in use. -/
theorem TableAt.since {S : List (Word × Nat)} {c : Nat} {heap : Memory}
    (table : TableAt p H h b n ks name m) (step : Since H [] S c m heap) (same : Frozen p m heap)
    (host : ¬p.readable 0#64) (gap : ∀ s ∈ S, ∀ q ∈ tableParts h b n ks, Apart s q) :
    TableAt p H h b n ks name heap :=
  table.stepped step same host fun s mem => .inr (gap s mem)

end BtcLean.Impl.ISA.RV64.Chain
