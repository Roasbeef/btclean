import BtcLean.Impl.ISA.BlockImages.BtcdDecodeAMD64
import BtcLean.Impl.ISA.RV64.Decode.GrowEnd
import BtcLean.Impl.ISA.X86.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # The end of the function grow of btcd on x86-64

  The function has a new chunk and an array with room for its pointer. It stores
  the pointer and makes the chunk the current one.

  Checked claims:

  * `leads_growEnd`: the script buffer has one more chunk.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given Now Fresh)
open BtcLean.Impl.ISA.RV64.Decode (Arena ArenaAt Chunk ChunkAt NewChunk Grown chunkSize
  climbs_snoc climbs_last climb)
open BtcLean.Impl.ISA.X86.Go Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word} {a : Word}

set_option maxRecDepth 65536 in
/-- The array at RAX has room for the pointer to the chunk. -/
theorem leads_growEnd (rt : Runtime G) {s : Arena} {n i cap k : Nat} {c : Chunk} {d : Word}
    {u : Nat → Word} {g : Flags} {m₁ heap : Memory}
    (code : Linked G.p BtcdDecodeAMD64.image heap)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (a, 72), (s.array, 8 * s.room)] []
      (G.deep + 104) (climb G.base s.size))
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 16), (a, 72), (s.array, 8 * s.room)],
        climb G.base s.size, m⟩ (r 4 + 18446744073709551512#64) G.deep
      [(r 4 + 18446744073709551512#64, 104), (r 4 + 8#64, 16), (a, 72), (d, 8 * cap),
        (c.box, 24), (c.data, c.size)]
      [(r 4 + 18446744073709551512#64, 104), (r 4 + 8#64, 16), (a, 72), (d, 8 * cap),
        (r 4, 8), (c.box, 24), (c.data, c.size)] [(c.box, 24), (c.data, c.size)] k heap)
    (mid : Midway G 96 r m u heap)
    (budget : climb G.base c.size ≤ k) (arena : ArenaAt G.base m₁ a s)
    (chunk : ChunkAt G.base heap c i) (enough : n ≤ c.size) (larger : s.size < c.size)
    (place : Fresh G.base m heap [(s.array, 8 * s.room)] (d, 8 * cap))
    (slots : Owned (reads G.p) (writes G.p) 8 (d, 8 * cap)) (few : cap ≤ 1024)
    (fit : s.chunks.length < cap)
    (one : Apart (a, 72) (d, 8 * cap)) (two : Apart (a, 72) (c.box, 24))
    (four : Apart (d, 8 * cap) (c.box, 24))
    (five : Apart (d, 8 * cap) (c.data, c.size)) (six : Apart (c.box, 24) (c.data, c.size))
    (seven : Apart (r 4 + 18446744073709551512#64, 104) (d, 8 * cap))
    (home : Apart (d, 8 * cap) (r 4, 8))
    (items : ∀ i, ∀ h : i < s.chunks.length,
      readLE heap (d + BitVec.ofNat 64 (8 * i)) 8 = s.chunks[i].box)
    (ptr : readLE heap a 8 = d) (space : readLE heap (a + 16#64) 8 = BitVec.ofNat 64 cap)
    (used : readLE heap (a + 56#64) 8 = BitVec.ofNat 64 s.used)
    (alive : readLE heap (a + 64#64) 1 = 0#64)
    (u0 : u 0 = d) (u2 : u 2 = c.box) (u3 : u 3 = BitVec.ofNat 64 (s.chunks.length + 1))
    (u8 : u 8 = a) :
    Leads G.p G.lib ⟨btcdAMD64ArenaGrowBase + 248#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ArenaGrowBase, r, f, m, fs⟩
        [(r 4 + 8#64, 16), (a, 72), (s.array, 8 * s.room)] (climb G.base s.size) fun _ heap =>
          Grown G.base m a s n heap) := by
  have self : Owned (reads G.p) (writes G.p) 8 (a, 72) := arena.self
  have barrier := rt.flag
  have own_box : Owned (reads G.p) (writes G.p) 8 (c.box, 24) := chunk.box
  have ptr' := chunk.ptr
  have len' := chunk.len
  have cap' := chunk.cap
  have size : c.size ≤ 4194304 := by
    have := chunk.few
    have := chunk.size
    interval_cases i <;> simp only [chunkSize] at this <;> omega
  xgo_resume 96
  xgo_run
  xgo_meet 0x754d56 [0 ↦ d, 2 ↦ c.box, 3 ↦ BitVec.ofNat 64 (s.chunks.length + 1), 8 ↦ a]
    with q heap₁
  xgo_run
  xgo_meet 0x754d8c [2 ↦ c.data, 8 ↦ a] with q₂ heap₂
  xgo_run
  xgo_return
  have after := now.stores
    (m' := storeLE 8 (storeLE 8 heap₂ (a + 24#64) c.data) (a + 48#64) 0#64) (by region)
  have room := after.room
  dsimp only at room
  refine ⟨c, i, d, cap, ⟨chunk.same (by region), made _ (.head _), made _ (.tail _ (.head _)), six⟩,
    enough, larger, place.last (after.held _ (.tail _ (.tail _ (.tail _ (.head _))))), four, five,
    ⟨self, slots, few, ?_, ?_, ?_, ?_, ?_, chunk.data,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      (Nat.add_le_add_left budget _).trans room⟩
  · rw [List.length_append, List.length_singleton]
    exact fit
  · x_fact
  · rw [List.length_append, List.length_singleton]
    x_fact
  · x_fact
  · intro j lt
    simp only [List.length_append, List.length_singleton] at lt
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · rw [List.getElem_append_left lt, ← items j lt]
      x_fact
    · rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      x_fact
      simp
  · x_fact
  · x_fact
  · x_fact
  · x_fact
  · x_fact
  · x_fact
  · exact .inr ⟨c.box, by simp⟩
  · refine climbs_snoc arena.climbs (fun e mem => ?_) chunk.few chunk.size
    rcases arena.last with ⟨none, _⟩ | ⟨b, last⟩
    · rw [none] at mem
      cases mem
    · exact (climbs_last arena.climbs last e mem).trans_lt larger
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact arena.most

end BtcLean.Impl.ISA.X86.BtcdDecode
