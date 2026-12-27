import BtcLean.Impl.ISA.BlockImages.BtcdDecodeRV64
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Decode.ArenaAt
import BtcLean.Impl.ISA.RV64.Decode.ChunkAt
import BtcLean.Impl.ISA.RV64.Decode.Gave
import BtcLean.Impl.ISA.RV64.Decode.GoRest

/-!
  # The end of the function rewindSlow of btcd on RV64

  The function has given all chunks but the last one away.

  Checked claims:

  * `leads_rewindEnd`: the script buffer has only the last chunk.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {a : Word}

set_option maxRecDepth 65536 in
/-- X6 has the address of the last chunk. The array of pointers is empty. -/
theorem leads_rewindEnd (rt : Runtime G) {s : Arena} {front : List Chunk} {c : Chunk} {i : Nat}
    {u : Nat → Word} {m₀ m₁ heap : Memory} {ws rs l : List (Word × Nat)} {cost cost' k : Nat}
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (code : Linked G.p BtcdDecodeRV64.image heap)
    (ready : Ready G S r m₀ rs l (G.deep + 80 + 120) cost')
    (now : Now G S ⟨r 2, ws, cost, m⟩ (r 2 + 18446744073709551496#64) (G.deep + 80)
      [(r 2 + 18446744073709551496#64, 120), (r 2 + 8#64, 8), (a, 72), (s.array, 8 * s.room)]
      [(r 2 + 18446744073709551496#64, 120), (r 2 + 8#64, 8), (a, 72), (s.array, 8 * s.room),
        (c.box, 24), (c.data, c.size)] [] k heap)
    (arena : ArenaAt G m₁ a s) (keep : Same (a, 72) m₁ heap) (all : s.chunks = front ++ [c])
    (chunk : ChunkAt G heap c i)
    (one : Apart (r 2 + 18446744073709551496#64, 120) (a, 72))
    (two : Apart (r 2 + 18446744073709551496#64, 120) (s.array, 8 * s.room))
    (three : Apart (a, 72) (s.array, 8 * s.room)) (four : Apart (a, 72) (c.box, 24))
    (five : Apart (s.array, 8 * s.room) (c.box, 24))
    (u2 : u 2 = r 2 + 18446744073709551496#64) (u27 : u 27 = G.thread) (u6 : u 6 = c.box)
    (u10 : u 10 = a) (back : readLE heap (r 2 + 18446744073709551496#64) 8 = r 1) :
    Leads G.p G.lib ⟨btcdRV64ArenaRewindBase + 220#64, u, heap⟩
      (Returned G ⟨btcdRV64ArenaRewindBase, r, m⟩ ws cost fun _ heap =>
        ArenaAt G heap a { s with chunks := [c] }) := by
  have barrier := rt.flag
  have self := arena.self
  have slots := arena.slots
  have few := arena.few
  have fit := arena.fit
  have ptr := (keep.read (by region)).trans arena.ptr
  have cap := (keep.read (by region)).trans arena.cap
  have data := (keep.read (by region)).trans arena.data
  have off := (keep.read (by region)).trans arena.off
  have used := (keep.read (by region)).trans arena.used
  have alive := (keep.read (by region)).trans arena.alive
  have box := chunk.box
  have ptr' := chunk.ptr
  have len' := chunk.len
  have cap' := chunk.cap
  rw [all, List.length_append, List.length_singleton] at fit
  go_rest 120
  go_run
  have some : BitVec.ofNat 64 s.room ≠ 0#64 := by bv_omega
  rw [ite_eq_right some]
  go_meet 0x29cd02 [5 ↦ s.array, 6 ↦ c.box, 7 ↦ BitVec.ofNat 64 s.room, 10 ↦ a] with q heap₁
  go_run
  go_meet 0x29cd42 [6 ↦ c.data, 10 ↦ a] with q₂ heap₂
  go_run
  go_return
  obtain ⟨data', size'⟩ : s.data = c.data ∧ s.size = c.size := by
    rcases arena.last with ⟨none, _⟩ | ⟨b, last⟩
    · rw [all] at none
      exact absurd none (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    · rw [all, List.getLast?_append, List.getLast?_singleton, Option.some_or] at last
      cases last
      exact ⟨rfl, rfl⟩
  refine ⟨self, slots, few, ?_, ?_, ?_, ?_, ?_, arena.bytes, ?_, ?_, ?_, ?_, ?_, ?_,
    .inr ⟨c.box, ?_⟩, ⟨List.pairwise_singleton _ _, fun d mem => arena.climbs.2 d ?_⟩,
    arena.inside, arena.low, arena.most⟩
  · exact Nat.le_trans (Nat.le_add_left 1 _) fit
  all_goals try dsimp only
  · rv_fact
  · rw [List.length_singleton]
    rv_fact
  · rv_fact
  · intro j lt
    obtain rfl : j = 0 := by simpa using lt
    rw [Nat.mul_zero, BitVec.add_zero]
    change _ = c.box
    rv_fact
  · rw [data']
    rv_fact
  · rw [size']
    rv_fact
  · rw [size']
    rv_fact
  · rv_fact
  · rv_fact
  · rv_fact
  · rw [data', size', List.getLast?_singleton]
  · rw [all, List.mem_singleton.mp mem]
    exact List.mem_append_right _ (.head _)

end BtcLean.Impl.ISA.RV64.Decode
