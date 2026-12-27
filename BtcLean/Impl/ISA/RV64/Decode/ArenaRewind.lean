import BtcLean.Impl.ISA.RV64.Chain.Go.Slots
import BtcLean.Impl.ISA.RV64.Decode.RewindLoop

/-!
  # The function rewindSlow of btcd on RV64

  A script buffer can have several chunks. The function keeps the largest one.
  The sizes of the chunks grow, so it is the last one.

  Checked claims:

  * `leads_rewind`: the function gives all chunks but the last one away.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {pool : Nat → Word}

/-- The address of a pointer in the array, and its value. -/
theorem arena_item {G : Program} {heap : Memory} {a : Word} {s : Arena}
    (arena : ArenaAt G heap a s) (j : Nat) (lt : j < s.chunks.length) :
    Part (BitVec.ofNat 64 j <<< 3 + s.array, 8) (s.array, 8 * s.room) ∧
    Owned G.p.readable G.p.writable 8 (BitVec.ofNat 64 j <<< 3 + s.array, 8) ∧
      readLE heap (BitVec.ofNat 64 j <<< 3 + s.array) 8 = s.chunks[j].box := by
  have shift : BitVec.ofNat 64 j <<< 3 + s.array = s.array + BitVec.ofNat 64 (8 * j) := by
    rw [BitVec.add_comm, Nat.mul_comm]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq]
  rw [shift]
  have low := lt_of_lt_of_le lt arena.fit
  exact ⟨word_part _ low, word_owned arena.slots low, arena.items j lt⟩

set_option maxRecDepth 65536 in
/-- The loop that looks for the largest chunk. X5 has the best index so far, and X6 has the
next one. -/
private theorem leads_rewindFind {G : Program} {a : Word} {s : Arena} {heap : Memory}
    {post : Btcd.RiscV.State → Prop} (code : Linked G.p BtcdDecodeRV64.image heap)
    (arena : ArenaAt G heap a s) (chunks : ∀ c ∈ s.chunks, ∃ i, ChunkAt G heap c i)
    (next : ∀ u : Nat → Word, u 2 = r 2 + 18446744073709551496#64 → u 27 = G.thread →
      u 5 = BitVec.ofNat 64 (s.chunks.length - 1) → u 7 = s.array →
      u 8 = BitVec.ofNat 64 s.chunks.length → u 10 = a →
      Leads G.p G.lib ⟨btcdRV64ArenaRewindBase + 108#64, u, heap⟩ post) :
    ∀ k j, j + k = s.chunks.length → 0 < j → ∀ u : Nat → Word,
      u 2 = r 2 + 18446744073709551496#64 → u 27 = G.thread → u 5 = BitVec.ofNat 64 (j - 1) →
      u 6 = BitVec.ofNat 64 j → u 10 = a →
      Leads G.p G.lib ⟨btcdRV64ArenaRewindBase + 46#64, u, heap⟩ post := by
  have self := arena.self
  have slots := arena.slots
  have few := arena.few
  have fit := arena.fit
  have ptr := arena.ptr
  have count := arena.count
  have item := arena_item arena
  intro k
  induction k with
  | zero =>
    intro j eq some u u2 u27 u5 u6 u10
    go_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by omega))]
    refine next _ ?_ ?_ ?_ ?_ ?_ ?_ <;> try rw [← eq, Nat.add_zero]
    all_goals rv_fact
  | succ k ih =>
    intro j eq some u u2 u27 u5 u6 u10
    obtain ⟨-, own, at_⟩ := item j (by omega)
    obtain ⟨-, own', at'⟩ := item (j - 1) (by omega)
    rw [BitVec.add_comm] at own' at'
    obtain ⟨i, chunk⟩ := chunks _ (List.getElem_mem (show j < s.chunks.length by omega))
    obtain ⟨i', chunk'⟩ := chunks _ (List.getElem_mem (show j - 1 < s.chunks.length by omega))
    have box := chunk.box
    have box' := chunk'.box
    have len := chunk.len
    have len' := chunk'.len
    have less := List.pairwise_iff_getElem.mp arena.climbs.1 (j - 1) j (by omega) (by omega)
      (by omega)
    go_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    go_run
    rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
    go_run
    have small := chunk.size_le
    have small' := chunk'.size_le
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    go_run 46
    refine ih (j + 1) (by omega) (by omega) _ ?_ ?_ ?_ ?_ ?_
    · rv_fact
    · rv_fact
    · rw [Nat.add_sub_cancel]
      rv_fact
    · rw [BitVec.ofNat_add]
      rv_fact
    · rv_fact

set_option maxRecDepth 65536 in
/-- The function keeps the last chunk of the script buffer at X10. -/
theorem leads_rewind (rt : Runtime G) (pools : ScriptPools G pool) (gl : PoolGlobals G S pool)
    {s : Arena} {front : List Chunk} {c : Chunk} (jumps : Linked G.p BtcdJumpsRV64.image m)
    (code : Linked G.p BtcdDecodeRV64.image m) (all : s.chunks = front ++ [c])
    (ready : Ready G S r m [(r 2 + 8#64, 8), (r 10, 72), (s.array, 8 * s.room)]
      (c.ranges ++ chunkRanges front) (G.deep + 80 + 120) (6 * G.fee))
    (able : ∀ t ∈ chunkRanges front, Able G S t)
    (pairs : (c.ranges ++ chunkRanges front).Pairwise Apart)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8)) (arena : ArenaAt G m (r 10) s)
    (chunks : ∀ c ∈ s.chunks, ∃ i, ChunkAt G m c i) (far : ∀ t ∈ chunkRanges front, Off G t) :
    Leads G.p G.lib ⟨btcdRV64ArenaRewindBase, r, m⟩
      (Gave G ⟨btcdRV64ArenaRewindBase, r, m⟩
        [(r 2 + 8#64, 8), (r 10, 72), (s.array, 8 * s.room)] (chunkRanges front) (6 * G.fee)
          fun _ heap => ArenaAt G heap (r 10) { s with chunks := [c] }) := by
  have self := arena.self
  have slots := arena.slots
  have few := climbs_few arena.climbs
  obtain ⟨one, two, three⟩ := List.pairwise_append.mp pairs
  have owned : Pool G S _ _ (rewindHeld r (r 10) s c) _ _ := (ready.pool (l := c.ranges)
    (hs := chunkRanges front) (n := 120) (sp := r 2 + 18446744073709551496#64) able
    (fun t mem u at_ => (three u at_ t mem).symm) (by omega) (by
      rw [BitVec.sub_eq_add_neg]
      rfl))
  replace ready : Ready G S r m [(r 2 + 8#64, 8), (r 10, 72), (s.array, 8 * s.room)]
      [(c.box, 24), (c.data, c.size)] _ _ :=
    ready.known (l := c.ranges) (hs := chunkRanges front)
  refine Leads.mono ?_ fun _ (h : Gave G _ ([(r 2 + 8#64, 8), (r 10, 72), (s.array, 8 * s.room)] ++
    chunkRanges front) _ _ _ _) => h.narrow fun x one two => outside_iff.mpr fun t mem hit =>
      (List.mem_append.mp mem).elim (fun mem => outside_iff.mp one t mem hit)
        fun mem => outside_iff.mp two t mem hit
  go_start 120
  go_run 46
  have size : s.chunks.length = front.length + 1 := by
    rw [all, List.length_append, List.length_singleton]
  have before : ArenaAt G (storeLE 8 (storeLE 8 m (r 2 + 18446744073709551496#64) (r 1))
      (r 2 + 18446744073709551496#64) (r 1)) (r 10) s := arena.same (by region) (by region)
  have keep := owned.same (w := [(r 2 + 18446744073709551496#64, 120)]) (by region)
    (m' := storeLE 8 (storeLE 8 m (r 2 + 18446744073709551496#64) (r 1))
      (r 2 + 18446744073709551496#64) (r 1)) (by region)
  have chunks' : ∀ e ∈ s.chunks, ∃ i, ChunkAt G (storeLE 8 (storeLE 8 m
      (r 2 + 18446744073709551496#64) (r 1)) (r 2 + 18446744073709551496#64) (r 1)) e i := by
    intro e mem
    obtain ⟨i, chunk⟩ := chunks e mem
    refine ⟨i, chunk.same ?_⟩
    rw [all] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact keep _ (List.mem_flatMap.mpr ⟨e, mem, .head _⟩)
    · rw [List.mem_singleton.mp mem]
      region
  have now' := now.stores (m' := storeLE 8 (storeLE 8 m (r 2 + 18446744073709551496#64) (r 1))
      (r 2 + 18446744073709551496#64) (r 1)) (by region)
  have owned' := owned.stores now.able (m' := storeLE 8 (storeLE 8 m
    (r 2 + 18446744073709551496#64) (r 1)) (r 2 + 18446744073709551496#64) (r 1)) (by region)
  refine leads_rewindFind (r := r) code before chunks' (fun u u2 u27 u5 u7 u8 u10 => ?_)
    front.length 1 (by omega) (by decide) _ ?_ ?_ ?_ ?_ ?_
  · rw [size, Nat.add_sub_cancel] at u5
    rw [size] at u8
    have last : s.chunks[front.length]'(by omega) = c := by simp [all]
    obtain ⟨part, own, at_⟩ := arena_item arena front.length (by omega)
    rw [last] at at_
    have fit := arena.fit
    go_run
    rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
    go_run 144
    refine leads_rewindLoop rt pools gl ready arena all spill ?_ ?_ ?_ ?_ ?_ ?_ ?_ front 0 _ _ _ _ _
      _ jumps code ((now.widen (hs := chunkRanges front)).stores ?_) (owned.stores now.able ?_)
      two far (fun e mem => ?_) ?_ ?_ (Nat.zero_add _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    iterate 9 region
    · obtain ⟨i, chunk⟩ := chunks e (all ▸ List.mem_append_left _ mem)
      exact ⟨i, chunk.same (owned.same (w := rewindRanges r (r 10) s) (by region) (by region) _
        (List.mem_flatMap.mpr ⟨e, mem, .head _⟩))⟩
    · obtain ⟨i, chunk⟩ := chunks c (all ▸ List.mem_append_right _ (.head _))
      exact ⟨i, chunk.same (by region)⟩
    · rw [Nat.mul_zero, BitVec.add_zero]
      refine BoxesAt.front (ds := [c]) ?_
      rw [← all]
      exact boxes_at (arena.same (by region) (by region)).items
    · have := Nat.mul_le_mul_left (2 * G.fee) (show front.length ≤ 3 by omega)
      omega
    · region
    all_goals rv_fact
    all_goals exact (Same.read (r := (s.array, 8 * s.room)) (by region) part).trans at_
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Decode
