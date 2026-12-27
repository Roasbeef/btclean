import BtcLean.Impl.ISA.BlockImages.BtcdDecodeRV64
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Decode.ArenaAt
import BtcLean.Impl.ISA.RV64.Decode.GoRest
import BtcLean.Impl.ISA.RV64.Decode.NewChunk
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolCall

/-!
  # The end of the function grow of btcd on RV64

  The function has a new chunk and an array with room for its pointer. It stores
  the pointer and makes the chunk the current one.

  Checked claims:

  * `leads_growEnd`: the script buffer has one more chunk.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

/-- The script buffer at `a` has a new current chunk with at least `n` bytes. The
heap still has room for all larger chunks. -/
def Grown (G : Program) (m : Memory) (a : Word) (s : Arena) (n : Nat) (heap : Memory) : Prop :=
  ∃ c i d cap, NewChunk G m heap c i ∧ n ≤ c.size ∧ s.size < c.size ∧
    Fresh G m heap [(s.array, 8 * s.room)] (d, 8 * cap) ∧ Apart (d, 8 * cap) (c.box, 24) ∧
      Apart (d, 8 * cap) (c.data, c.size) ∧
        ArenaAt G heap a ⟨d, cap, s.chunks ++ [c], c.data, c.size, 0, s.used⟩ ∧
          G.heap.room m + climb G c.size ≤ G.heap.room heap + climb G s.size

set_option maxRecDepth 65536 in
/-- The array at X10 has room for the pointer to the chunk. -/
theorem leads_growEnd (rt : Runtime G) {s : Arena} {n i cap k : Nat} {c : Chunk} {d : Word}
    {u : Nat → Word} {m₁ heap : Memory} (jumps : Linked G.p BtcdJumpsRV64.image heap)
    (code : Linked G.p BtcdDecodeRV64.image heap)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (r 10, 72), (s.array, 8 * s.room)] []
      (G.deep + 104) (climb G s.size))
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 16), (r 10, 72), (s.array, 8 * s.room)],
        climb G s.size, m⟩ (r 2 + 18446744073709551512#64) G.deep
      [(r 2 + 18446744073709551512#64, 104), (r 2 + 8#64, 16), (r 10, 72), (d, 8 * cap),
        (c.box, 24), (c.data, c.size)]
      [(r 2 + 18446744073709551512#64, 104), (r 2 + 8#64, 16), (r 10, 72), (d, 8 * cap),
        (c.box, 24), (c.data, c.size)] [(c.box, 24), (c.data, c.size)] k heap)
    (budget : climb G c.size ≤ k) (arena : ArenaAt G m₁ (r 10) s) (chunk : ChunkAt G heap c i)
    (enough : n ≤ c.size) (larger : s.size < c.size)
    (place : Fresh G m heap [(s.array, 8 * s.room)] (d, 8 * cap))
    (slots : Owned G.p.readable G.p.writable 8 (d, 8 * cap)) (few : cap ≤ 1024)
    (fit : s.chunks.length < cap)
    (one : Apart (r 10, 72) (d, 8 * cap)) (two : Apart (r 10, 72) (c.box, 24))
    (four : Apart (d, 8 * cap) (c.box, 24))
    (five : Apart (d, 8 * cap) (c.data, c.size)) (six : Apart (c.box, 24) (c.data, c.size))
    (seven : Apart (r 2 + 18446744073709551512#64, 104) (d, 8 * cap))
    (items : ∀ i, ∀ h : i < s.chunks.length,
      readLE heap (d + BitVec.ofNat 64 (8 * i)) 8 = s.chunks[i].box)
    (ptr : readLE heap (r 10) 8 = d) (space : readLE heap (r 10 + 16#64) 8 = BitVec.ofNat 64 cap)
    (used : readLE heap (r 10 + 56#64) 8 = BitVec.ofNat 64 s.used)
    (alive : readLE heap (r 10 + 64#64) 1 = 0#64)
    (u2 : u 2 = r 2 + 18446744073709551512#64) (u27 : u 27 = G.thread) (u5 : u 5 = c.box)
    (u6 : u 6 = r 10) (u10 : u 10 = d) (u11 : u 11 = BitVec.ofNat 64 (s.chunks.length + 1))
    (back : readLE heap (r 2 + 18446744073709551512#64) 8 = r 1) :
    Leads G.p G.lib ⟨btcdRV64ArenaGrowBase + 230#64, u, heap⟩
      (Returned G ⟨btcdRV64ArenaGrowBase, r, m⟩
        [(r 2 + 8#64, 16), (r 10, 72), (s.array, 8 * s.room)] (climb G s.size) fun _ heap =>
          Grown G m (r 10) s n heap) := by
  have self := arena.self
  have barrier := rt.flag
  have own_box := chunk.box
  have ptr' := chunk.ptr
  have len' := chunk.len
  have cap' := chunk.cap
  have size : c.size ≤ 4194304 := by
    have := chunk.few
    have := chunk.size
    interval_cases i <;> simp only [chunkSize] at this <;> omega
  have slot : BitVec.ofNat 64 (s.chunks.length + 1) + 18446744073709551615#64 =
      BitVec.ofNat 64 s.chunks.length := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have shift : BitVec.ofNat 64 s.chunks.length <<< 3 = BitVec.ofNat 64 (8 * s.chunks.length) := by
    rw [Nat.mul_comm]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq]
  go_rest 104
  go_run
  rw [slot, shift, BitVec.add_comm _ d]
  go_meet 0x29cb7e [5 ↦ c.box, 6 ↦ r 10, 8 ↦ d + BitVec.ofNat 64 (8 * s.chunks.length)]
    with q heap₁
  go_run
  go_meet 0x29cbb2 [5 ↦ c.data, 6 ↦ r 10] with q heap₂
  go_run
  go_return
  have after := now.stores
    (m' := storeLE 8 (storeLE 8 heap₂ (r 10 + 24#64) c.data) (r 10 + 48#64) 0#64) (by region)
  have room := after.room
  dsimp only at room
  refine ⟨c, i, d, cap, ⟨chunk.same (by region), made _ (.head _), made _ (.tail _ (.head _)), six⟩,
    enough, larger, place.last (after.held _ (.tail _ (.tail _ (.tail _ (.head _))))), four, five,
    ⟨self, slots, few, ?_, ?_, ?_, ?_, ?_, chunk.data,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
  · rw [List.length_append, List.length_singleton]
    exact fit
  · rv_fact
  · rw [List.length_append, List.length_singleton]
    rv_fact
  · rv_fact
  · intro j lt
    simp only [List.length_append, List.length_singleton] at lt
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · rw [List.getElem_append_left lt, ← items j lt]
      rv_fact
    · rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rv_fact
      simp
  · rv_fact
  · rv_fact
  · rv_fact
  · rv_fact
  · rv_fact
  · rv_fact
  · exact .inr ⟨c.box, by simp⟩
  · refine climbs_snoc arena.climbs (fun e mem => ?_) chunk.few chunk.size
    rcases arena.last with ⟨none, _⟩ | ⟨b, last⟩
    · rw [none] at mem
      cases mem
    · exact (climbs_last arena.climbs last e mem).trans_lt larger
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact arena.most

end BtcLean.Impl.ISA.RV64.Decode
