import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheShape
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.EntryAt
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.Ring
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.RowAt

/-!
# A coin cache in memory

The object of `CCoinsViewCache` has 456 bytes. The address of the parent view is at 8 and the
sentinel of the changed entries at 256. The hash table starts at 368: the key of the hash
function, the pool, the array, the number of buckets at 400, the first node at 408, the number
of entries at 416, the growth policy at 424 and the place for a single bucket at 440.

Checked claims:

* `CacheAt.through`: the cache survives a step that is apart from its ranges.
* `CacheAt.beside`: the step may also change the state of the growth policy.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {v : Word} {s : CacheShape} {e : Entry}
  {q : Word × Nat} {F T : List (Word × Nat)} {R : Memory → Nat → Prop} {k : Nat} {m heap : Memory}

/-- The highest number of entries. -/
abbrev entryLimit : Nat := 8388600

/-- The bucket array of the shape `s` for the object at `v`. -/
def ArrayAt (H : Heap (Data p)) (v : Word) (s : CacheShape) (m : Memory) : Prop :=
  s.count = 1 ∧ s.array = v + 440#64 ∨ 1 < s.count ∧ s.count ≤ 18 ∨
    18 < s.count ∧ H.block m s.array (8 * s.count) ∧ s.array ≠ 0#64

/-- The table of the cache at `v`. -/
structure CacheAt (p : Permissions) (H : Heap (Data p)) (v : Word) (s : CacheShape)
    (m : Memory) : Prop where
  /-- The program may use the object. -/
  object : Owned p.readable p.writable 8 (v, 456)
  /-- The object is in use. -/
  taken : H.Owned m v 456
  /-- The first word of the key. -/
  k0 : readLE m (v + 368#64) 8 = s.k0
  /-- The second word of the key. -/
  k1 : readLE m (v + 376#64) 8 = s.k1
  /-- The pool. -/
  pool : readLE m (v + 384#64) 8 = s.pool
  /-- The object of the pool is a part of the object of the cache. -/
  place : s.pool = v + 56#64
  /-- The array of the buckets. -/
  array : readLE m (v + 392#64) 8 = s.array
  /-- The number of buckets. -/
  count : readLE m (v + 400#64) 8 = BitVec.ofNat 64 s.count
  /-- The number of entries. -/
  size : readLE m (v + 416#64) 8 = BitVec.ofNat 64 s.entries.length
  /-- The highest load, the number one in binary floating point. -/
  factor : readLE m (v + 424#64) 4 = 1065353216#64
  /-- There is a bucket. -/
  some : 0 < s.count
  /-- The number of buckets has a bound. -/
  few : s.count ≤ 2 ^ 25
  /-- So has the number of entries. -/
  less : s.entries.length ≤ entryLimit
  /-- The program may use the array. -/
  owned : Owned p.readable p.writable 8 (s.array, 8 * s.count)
  /-- The place of the array. -/
  held : ArrayAt H v s m
  /-- The list and the buckets. -/
  row : ∃ slot, RowAt m s.array (v + 408#64) s.count slot s.nodes ∧
    ∀ e ∈ s.entries, slot e.node = s.bucketOf e.key
  /-- The entries. -/
  entries : ∀ e ∈ s.entries, CacheEntryAt p H e m
  /-- Every outpoint has one entry. -/
  distinct : (s.entries.map Entry.key).Nodup
  /-- The changed entries. -/
  ring : Links m (v + 256#64) s.ring (v + 256#64)
  /-- Each of them is in the ring once. -/
  once : s.ring.Nodup
  /-- The members of the ring are the entries with a flag. -/
  ringed : ∀ q, q ∈ s.ring ↔ ∃ e ∈ s.entries, (e.dirty = true ∨ e.fresh = true) ∧
    q = e.node + 8#64
  /-- The memory pool. -/
  pooled : PoolAt p H s.pool s.cells s.free s.rest s.links s.chunks m
  /-- The ranges do not overlap. -/
  apart : (s.ranges v).Pairwise Apart

/-- A cell of the pool for each entry. -/
theorem CacheShape.range_mem (mem : e ∈ s.entries) :
    e.range ∈ s.rest :: (s.free ++ s.cells) := by
  simp only [cells, List.mem_cons, List.mem_append, List.mem_map]
  exact .inr (.inr (.inr (.inl ⟨e, mem, rfl⟩)))

/-- A slice of the part of the object behind the pool: the sentinel and the table. -/
theorem table_slice {o k n : Nat} (fit : 256 ≤ o ∧ o + k ≤ 256 + n) :
    Part (v + BitVec.ofNat 64 o, k) (v + 256#64, n) := by
  have eq : v + BitVec.ofNat 64 o = v + 256#64 + BitVec.ofNat 64 (o - 256) := by
    rw [BitVec.add_assoc, show 256#64 = BitVec.ofNat 64 256 from rfl, ← BitVec.ofNat_add,
      Nat.add_sub_cancel' fit.1]
  rw [eq]
  exact part_slice (by omega)

/-- The object consists of three parts. The second one is the pool. -/
theorem object_apart (one : Apart (v, 56) q) (two : Apart (v + 56#64, 200) q)
    (three : Apart (v + 256#64, 200) q) : Apart (v, 456) q := by
  intro x hit other
  simp only [Hits, Apart] at one two three hit
  rcases Nat.lt_or_ge (x - v).toNat 56 with lt | ge
  · exact one x lt other
  rcases Nat.lt_or_ge (x - v).toNat 256 with lt | more
  · exact two x (by bv_omega) other
  · exact three x (by bv_omega) other

/-- The object of the pool is a part of the object. -/
theorem CacheAt.pool_part (h : CacheAt p H v s m) : Part (s.pool, 200) (v, 456) := by
  rw [h.place]
  exact part_slice (o := 56) (by omega)

/-- A range that is apart from the cache is apart from the blocks of its pool. -/
theorem CacheAt.off_pool (h : CacheAt p H v s m) (off : ∀ f ∈ s.ranges v, Apart q f) :
    ∀ f ∈ poolParts s.pool s.links s.chunks, Apart q f := by
  intro f mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact (off _ (.head _)).mono_right h.pool_part
  · exact off f (.tail _ (List.mem_append_left _ mem))

/-- The object is apart from the other ranges. -/
theorem CacheAt.object_off (h : CacheAt p H v s m) : ∀ f ∈ (s.links ++ s.chunks) ++
    (s.large ++ s.entries.flatMap Entry.blocks), Apart (v, 456) f :=
  (List.pairwise_cons.mp h.apart).1

/-- The sentinel and the table are apart from the pool. -/
theorem CacheAt.pool_off (h : CacheAt p H v s m) :
    ∀ f ∈ poolParts s.pool s.links s.chunks, Apart (v + 256#64, 200) f := by
  intro f mem
  rcases List.mem_cons.mp mem with rfl | mem
  · rw [h.place]
    region
  · exact (h.object_off f (List.mem_append_left _ mem)).mono (part_slice (o := 256) (by omega))

/-- The object without its pool is apart from the pool. -/
theorem CacheAt.front_off (h : CacheAt p H v s m) :
    ∀ f ∈ poolParts s.pool s.links s.chunks, Apart (v, 56) f := by
  intro f mem
  rcases List.mem_cons.mp mem with rfl | mem
  · rw [h.place]
    region
  · exact (h.object_off f (List.mem_append_left _ mem)).mono (.head (by omega))

/-- New blocks of the pool are apart from the sentinel and the table. -/
theorem CacheAt.table_new (h : CacheAt p H v s m) {links chunks : List (Word × Nat)}
    (spread : Spread H m (poolParts s.pool s.links s.chunks) (poolParts s.pool links chunks)) :
    ∀ f ∈ poolParts s.pool links chunks, Apart (v + 256#64, 200) f := fun f mem =>
  (spread.apart (taken_part h.taken (part_slice (o := 256) (by omega)))
    (fun g at_ => (h.pool_off g at_).symm) f mem).symm

/-- New blocks of the pool are apart from the object. -/
theorem CacheAt.object_new (h : CacheAt p H v s m) {links chunks : List (Word × Nat)}
    (parts : (poolParts s.pool links chunks).Pairwise Apart)
    (spread : Spread H m (poolParts s.pool s.links s.chunks) (poolParts s.pool links chunks)) :
    ∀ f ∈ links ++ chunks, Apart (v, 456) f := fun f mem =>
  object_apart
    (spread.apart (taken_part h.taken (.head (by omega))) (fun g at_ => (h.front_off g at_).symm) f
      (.tail _ mem)).symm
    (h.place ▸ (List.pairwise_cons.mp parts).1 f mem)
    (h.table_new spread f (.tail _ mem))

/-- The object is apart from the cells of the pool. -/
theorem CacheAt.cell_off (h : CacheAt p H v s m) (mem : q ∈ s.rest :: (s.free ++ s.cells)) :
    Apart (v, 456) q := by
  obtain ⟨f, inside, piece⟩ := h.pooled.inside q mem
  exact (h.object_off f (List.mem_append_left _ (List.mem_append_right _ inside))).mono_right
    piece.part

/-- A range that is apart from the cache is apart from its nodes. -/
theorem CacheAt.node_off (h : CacheAt p H v s m) (mem : e ∈ s.entries)
    (off : ∀ f ∈ s.ranges v, Apart q f) : Apart q e.range :=
  h.pooled.off (CacheShape.range_mem mem) (h.off_pool off)

/-- It is apart from the array of the buckets too. -/
theorem CacheAt.array_off (h : CacheAt p H v s m) (off : ∀ f ∈ s.ranges v, Apart q f) :
    Apart q (s.array, 8 * s.count) := by
  rcases h.held with ⟨one, at_⟩ | ⟨more, few⟩ | ⟨many, -, -⟩
  · rw [one, at_]
    exact (off _ (.head _)).mono_right (part_slice (o := 440) (k := 8) (by omega))
  · refine h.pooled.off ?_ (h.off_pool off)
    simp [CacheShape.cells, CacheShape.small, more, few]
  · refine off _ (.tail _ (List.mem_append_right _ (List.mem_append_left _ ?_)))
    simp [CacheShape.large, many]

/-- It is apart from the scripts. -/
theorem CacheShape.block_off (mem : e ∈ s.entries) (off : ∀ f ∈ s.ranges v, Apart q f) :
    ∀ b ∈ e.blocks, Apart q b := fun b inside =>
  off b (.tail _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨e, mem, inside⟩))))

/-- The array is in use. -/
theorem CacheAt.array_taken (h : CacheAt p H v s m) : H.Owned m s.array (8 * s.count) := by
  rcases h.held with ⟨one, at_⟩ | ⟨more, few⟩ | ⟨many, live, -⟩
  · rw [one, at_]
    exact taken_part h.taken (part_slice (o := 440) (k := 8) (by omega))
  · refine (h.pooled.cell (c := (s.array, 8 * s.count)) ?_).2
    simp [CacheShape.cells, CacheShape.small, more, few]
  · exact H.inside _ _ _ live

/-- The words of the object other than the place of a single bucket are apart from the array. -/
theorem CacheAt.words_off (h : CacheAt p H v s m) : Apart (v, 440) (s.array, 8 * s.count) := by
  have part : Part (v, 440) (v, 456) := .head (by omega)
  rcases h.held with ⟨one, at_⟩ | ⟨more, few⟩ | ⟨many, -, -⟩
  · rw [one, at_]
    region
  · refine (h.cell_off ?_).mono part
    simp [CacheShape.cells, CacheShape.small, more, few]
  · refine (h.object_off _ (List.mem_append_right _ (List.mem_append_left _ ?_))).mono part
    simp [CacheShape.large, many]

/-- The state of the growth policy is apart from the array. -/
theorem CacheAt.policy_off (h : CacheAt p H v s m) :
    Apart (v + 432#64, 8) (s.array, 8 * s.count) :=
  h.words_off.mono (part_slice (o := 432) (by omega))

/-- The cache survives a step that is apart from its ranges. The step may change the state of the
growth policy. -/
theorem CacheAt.beside (h : CacheAt p H v s m) (step : Through H R F T k m heap)
    (left : ∀ q ∈ F, ∀ f ∈ s.ranges v, Apart q f)
    (off : ∀ q ∈ T, Part q (v + 432#64, 8) ∨ ∀ f ∈ s.ranges v, Apart q f) :
    CacheAt p H v s heap := by
  have policy : Part (v + 432#64, 8) (v, 456) := part_slice (o := 432) (by omega)
  have both : ∀ q ∈ F ++ T, Part q (v + 432#64, 8) ∨ ∀ f ∈ s.ranges v, Apart q f := fun q mem =>
    (List.mem_append.mp mem).elim (fun mem => .inr (left q mem)) (off q)
  have pool (q : Word × Nat) (mem : q ∈ F ++ T) :
      ∀ f ∈ poolParts s.pool s.links s.chunks, Apart q f := fun f inside =>
    (both q mem).elim (fun part => (h.pool_off f inside).mono
      (part.trans (table_slice (o := 432) (by omega)))) fun off => h.off_pool off f inside
  have word (o : Nat) (n : Nat) (fit : o + n ≤ 432) :
      readLE heap (v + BitVec.ofNat 64 o) n = readLE m (v + BitVec.ofNat 64 o) n := by
    have low : Part (v + BitVec.ofNat 64 o, n) (v, 456) := part_slice (by omega)
    refine read_copied (step.copy (taken_part h.taken low) fun q mem => ?_)
    rcases both q mem with part | off
    · exact (slice_apart (by omega) (by omega)).mono part
    · exact (off _ (.head _)).mono_right low
  have node_off (e : Entry) (mem : e ∈ s.entries) (q : Word × Nat) (inside : q ∈ F ++ T) :
      Apart q e.range := h.pooled.off (CacheShape.range_mem mem) (pool q inside)
  have node (e : Entry) (mem : e ∈ s.entries) : Copy m heap e.node e.node 120 :=
    step.copy (h.entries e mem).taken fun q inside => node_off e mem q inside
  have array : Copy m heap s.array s.array (8 * s.count) :=
    step.copy h.array_taken fun q mem => (both q mem).elim h.policy_off.mono h.array_off
  have member (q : Word) (mem : q ∈ s.ring) : Copy m heap (q + 40#64) (q + 40#64) 16 := by
    obtain ⟨e, inside, -, rfl⟩ := (h.ringed q).mp mem
    rw [BitVec.add_assoc]
    exact copy_slice (node e inside) (o := 48) (k := 16) (by omega)
  refine { h with
    taken := step.owned h.taken fun f mem => left f mem _ (.head _)
    k0 := (word 368 8 (by omega)).trans h.k0
    k1 := (word 376 8 (by omega)).trans h.k1
    pool := (word 384 8 (by omega)).trans h.pool
    array := (word 392 8 (by omega)).trans h.array
    count := (word 400 8 (by omega)).trans h.count
    size := (word 416 8 (by omega)).trans h.size
    factor := (word 424 4 (by omega)).trans h.factor
    held := ?_
    row := ?_
    entries := fun e mem => ?_
    ring := ?_
    pooled := h.pooled.through step (fun q mem => pool q (List.mem_append_left _ mem))
      fun q mem => .inr (pool q (List.mem_append_right _ mem)) }
  · refine h.held.imp id (Or.imp id fun ⟨many, live, nonzero⟩ => ⟨many, ?_, nonzero⟩)
    exact step.blocks _ _ (by omega) nonzero live (outside_apart (a := s.array) (n := 8 * s.count)
      (fun q mem => h.array_off (left q mem)) (by
        rw [Hits, BitVec.sub_self]
        exact Nat.mul_pos (by decide) h.some))
  · obtain ⟨slot, row, place⟩ := h.row
    refine ⟨slot, row.copied (step.copy (taken_part h.taken (part_slice (o := 408) (k := 8)
      (by omega))) fun q mem => ?_) (fun x mem => ?_) array fun y mem => ?_, place⟩
    · rcases both q mem with part | off
      · exact Apart.mono (by region) part
      · exact (off _ (.head _)).mono_right (part_slice (o := 408) (k := 8) (by omega))
    · obtain ⟨e, inside, rfl⟩ := List.mem_map.mp mem
      exact copy_head (node e inside) (by omega)
    · obtain ⟨e, inside, rfl⟩ := List.mem_map.mp mem
      rw [place e inside]
      exact CacheShape.bucket_lt h.some _
  · refine (h.entries e mem).through step (step.owned (h.entries e mem).taken fun f inside =>
      node_off e mem f (List.mem_append_left _ inside)) fun b part q inside => ?_
    have node := node_off e mem q inside
    simp only [Entry.body, List.mem_cons] at part
    rcases part with rfl | rfl | part
    · exact node.mono_right (by region)
    · exact node.mono_right (by region)
    · rcases both q inside with here | off
      · exact (h.object_off b (List.mem_append_right _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨e, mem, part⟩)))).mono (here.trans policy)
      · exact CacheShape.block_off mem off b part
  · refine h.ring.same (fun x mem => ?_) fun x mem => ?_
    · rcases List.mem_cons.mp mem with rfl | mem
      · have := word 304 8 (by omega)
        simpa only [nextLink, BitVec.add_assoc, addLiterals] using this
      · have := copy_slice (member x mem) (o := 8) (k := 8) (by omega)
        rw [BitVec.add_assoc] at this
        exact read_copied this
    · rcases List.mem_append.mp mem with mem | mem
      · exact read_copied (copy_head (member x mem) (by omega))
      · rw [List.mem_singleton.mp mem]
        have := word 296 8 (by omega)
        simpa only [lastLink, BitVec.add_assoc, addLiterals] using this

/-- The cache survives a step that is apart from its ranges. -/
theorem CacheAt.through (h : CacheAt p H v s m) (step : Through H R F T k m heap)
    (off : ∀ q ∈ F ++ T, ∀ f ∈ s.ranges v, Apart q f) : CacheAt p H v s heap :=
  h.beside step (fun q mem => off q (List.mem_append_left _ mem))
    fun q mem => .inr (off q (List.mem_append_right _ mem))

end BtcLean.Impl.ISA.RV64.Chain
