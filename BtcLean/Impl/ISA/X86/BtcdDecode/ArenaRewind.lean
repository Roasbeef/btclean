import BtcLean.Impl.ISA.X86.BtcdDecode.ArenaRelease
import BtcLean.Impl.ISA.X86.BtcdDecode.RewindFind
import BtcLean.Impl.ISA.X86.BtcdDecode.RewindLoop

/-!
  # The function rewindSlow of btcd on x86-64

  A script buffer can have several chunks. The function keeps the largest one.
  The sizes of the chunks grow, so it is the last one.

  Checked claims:

  * `leads_rewind`: the function gives all chunks but the last one away.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Able Given Off count_le)
open BtcLean.Impl.ISA.RV64.Decode (Arena ArenaAt Chunk ChunkAt arena_item boxes_at BoxesAt
  chunkRanges climbs_few)
open BtcLean.Impl.ISA.X86.Go Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}
  {pool : Nat → Word}

set_option maxRecDepth 65536 in
/-- The function keeps the last chunk of the script buffer at RAX. -/
theorem leads_rewind (rt : Runtime G) (pools : ScriptPools G pool) (gl : PoolGlobals G S pool)
    {s : Arena} {front : List Chunk} {c : Chunk} (code : Linked G.p BtcdDecodeAMD64.image m)
    (all : s.chunks = front ++ [c])
    (ready : Ready G S r m [(r 4 + 8#64, 8), (r 0, 72), (s.array, 8 * s.room)]
      (c.ranges ++ chunkRanges front) (G.deep + 88 + 120) (6 * G.fee))
    (able : ∀ t ∈ chunkRanges front, Able G.base S t)
    (pairs : (c.ranges ++ chunkRanges front).Pairwise Apart)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8)) (arena : ArenaAt G.base m (r 0) s)
    (chunks : ∀ c ∈ s.chunks, ∃ i, ChunkAt G.base m c i)
    (far : ∀ t ∈ chunkRanges front, Off G.base t) :
    Leads G.p G.lib ⟨btcdAMD64ArenaRewindBase, r, f, m, fs⟩
      (Gave G ⟨btcdAMD64ArenaRewindBase, r, f, m, fs⟩
        [(r 4 + 8#64, 8), (r 0, 72), (s.array, 8 * s.room)] (chunkRanges front) (6 * G.fee)
          fun _ heap => ArenaAt G.base heap (r 0) { s with chunks := [c] }) := by
  have self : Owned (reads G.p) (writes G.p) 8 (r 0, 72) := arena.self
  have slots : Owned (reads G.p) (writes G.p) 8 (s.array, 8 * s.room) := arena.slots
  have few := climbs_few arena.climbs
  have fit := arena.fit
  have ptr := arena.ptr
  have count := arena.count
  have size : s.chunks.length = front.length + 1 := by
    rw [all, List.length_append, List.length_singleton]
  have six : Apart (r 0, 72) (r 4, 8) := fun x hit other =>
    ready.clear (r 0, 72) (.tail _ (.head _)) x other hit
  have ten : Apart (s.array, 8 * s.room) (r 4, 8) := fun x hit other =>
    ready.clear (s.array, 8 * s.room) (.tail _ (.tail _ (.head _))) x other hit
  obtain ⟨one, two, three⟩ := List.pairwise_append.mp pairs
  have owned := ready.pool (l := c.ranges) (hs := chunkRanges front) (n := 120)
    (sp := r 4 + 18446744073709551496#64) able
    (fun t mem u at_ => by
      rcases List.mem_cons.mp at_ with rfl | at_
      · exact off_return ready (far t mem) _ (.head _)
      · exact fun x hit other => three u at_ t mem x other hit)
    (by omega) (by
      rw [BitVec.sub_eq_add_neg]
      rfl)
  replace ready : Ready G S r m [(r 4 + 8#64, 8), (r 0, 72), (s.array, 8 * s.room)]
      [(c.box, 24), (c.data, c.size)] _ _ :=
    ready.known (l := c.ranges) (hs := chunkRanges front)
  refine Leads.mono ?_ fun _ (h : Gave G _ ([(r 4 + 8#64, 8), (r 0, 72),
    (s.array, 8 * s.room)] ++ chunkRanges front) _ _ _ _) =>
    h.narrow fun x one two => outside_iff.mpr fun t mem => ?_
  · xgo_start 112
    xgo_run 37
    have before : ArenaAt G.base (storeLE 8 m (r 4 + 18446744073709551608#64) (r 5)) (r 0) s :=
      arena.same (by region) (by region)
    have keep := owned.same (w := [(r 4 + 18446744073709551496#64, 120)]) (fun q mem => by
      rcases List.mem_singleton.mp mem with rfl
      exact ⟨_, .head _, .refl⟩)
      (m' := storeLE 8 m (r 4 + 18446744073709551608#64) (r 5)) (by region)
    have chunks' : ∀ e ∈ s.chunks,
        ∃ i, ChunkAt G.base (storeLE 8 m (r 4 + 18446744073709551608#64) (r 5)) e i := by
      intro e mem
      obtain ⟨i, chunk⟩ := chunks e mem
      refine ⟨i, chunk.same ?_⟩
      rw [all] at mem
      rcases List.mem_append.mp mem with mem | mem
      · exact keep _ (List.mem_flatMap.mpr ⟨e, mem, .head _⟩)
      · rw [List.mem_singleton.mp mem]
        region
    refine leads_rewindFind (r := r) (m := m) code ready (now.stores (by region)) before chunks'
      (fun u g mid u0 u2 u8 u9 => ?_) front.length 1 (by omega) (by decide) _ _ ?_ ?_ ?_ ?_
    · rw [size, Nat.add_sub_cancel] at u2
      rw [size] at u8
      have last : s.chunks[front.length]'(by omega) = c := by simp [all]
      obtain ⟨part, own, at_⟩ := arena_item (G := G.base) arena front.length (by omega)
      rw [last] at at_
      rw [BitVec.add_comm] at at_
      have fit := arena.fit
      have box : Owned (reads G.p) (writes G.p) 8 (s.chunks[front.length].box, 24) := by
        obtain ⟨i, chunk⟩ := chunks c (all ▸ List.mem_append_right _ (.head _))
        rw [last]
        exact chunk.box
      xgo_resume 112
      xgo_run
      rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
      xgo_run 160
      refine leads_rewindLoop rt pools gl ready arena all spill ?_ ?_ ?_ ?_ ?_ ?_ ?_ six ten
        ?_ front 0 _ _ _ _ _ _ _ code ((now.widen (hs := chunkRanges front)).stores ?_)
        (owned.stores now.able ?_) two far (fun e mem => ?_) ?_ ?_ (Nat.zero_add _) ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      iterate 10 region
      · obtain ⟨i, chunk⟩ := chunks e (all ▸ List.mem_append_left _ mem)
        exact ⟨i, chunk.same (by
          refine owned.same (w := [(r 4 + 18446744073709551496#64, 120), (r 4 + 8#64, 8)])
            (fun q mem => ?_) (by region) _ (List.mem_flatMap.mpr ⟨e, mem, .head _⟩)
          rcases List.mem_cons.mp mem with rfl | mem
          · exact ⟨_, .head _, .refl⟩
          · rw [List.mem_singleton.mp mem]
            exact ⟨_, .tail _ (.head _), .refl⟩)⟩
      · obtain ⟨i, chunk⟩ := chunks c (all ▸ List.mem_append_right _ (.head _))
        exact ⟨i, chunk.same (by region)⟩
      · rw [Nat.mul_zero, BitVec.add_zero]
        refine BoxesAt.front (ds := [c]) ?_
        rw [← all]
        exact boxes_at (arena.same (by region) (by region)).items
      · have := Nat.mul_le_mul_left (2 * G.fee) (show front.length ≤ 3 by omega)
        omega
      · region
      case refine_21 => xgo_midway
      case refine_22 => rfl
      all_goals x_fact
    · xgo_midway
    all_goals x_fact
  · rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact outside_iff.mp one _ (.head _)
      · exact outside_iff.mp one t (.tail _ mem)
    · exact outside_iff.mp two t mem

end BtcLean.Impl.ISA.X86.BtcdDecode
