import BtcLean.Impl.ISA.RV64.Decode.GrowMid
import BtcLean.Impl.ISA.RV64.Decode.PoolGlobals
import BtcLean.Impl.ISA.RV64.Decode.ScriptPools

/-!
  # The new chunk in the function grow of btcd on RV64

  The function knows the class of the chunk. It tries to receive a chunk from
  the channel of the class. If there is none, it calls `Pool.Get`.

  Checked claims:

  * `leads_growTake`: the script buffer has one more chunk.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {pool : Nat → Word}

set_option maxRecDepth 65536 in
/-- The function is about to call `selectnbrecv`. -/
private theorem leads_growReceive (rt : Runtime G) (msg : MessageLibrary G)
    (tables : DecodeTables G S)
    (pools : ScriptPools G pool) (gl : PoolGlobals G S pool) {s : Arena} {n i : Nat}
    {u : Nat → Word} {heap : Memory} (jumps : Linked G.p BtcdJumpsRV64.image heap)
    (code : Linked G.p BtcdDecodeRV64.image heap)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (r 10, 72), (s.array, 8 * s.room)] []
      (G.deep + 104) (climb G s.size))
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 16), (r 10, 72), (s.array, 8 * s.room)],
        climb G s.size, m⟩ (r 2 + 18446744073709551512#64) G.deep
      [(r 2 + 18446744073709551512#64, 104), (r 2 + 8#64, 16), (r 10, 72),
        (s.array, 8 * s.room)]
      [(r 2 + 18446744073709551512#64, 104), (r 2 + 8#64, 16), (r 10, 72),
        (s.array, 8 * s.room)] [] (climb G s.size) heap)
    (arena : ArenaAt G heap (r 10) s)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16)) (few : i < 4)
    (enough : n ≤ chunkSize i) (larger : s.size < chunkSize i)
    (u1 : u 1 = 2738912#64)
    (u2 : u 2 = r 2 + 18446744073709551512#64) (u27 : u 27 = G.thread)
    (u10 : u 10 = r 2 + 18446744073709551608#64) (u11 : u 11 = readLE S.start (pool i) 8)
    (back : readLE heap (r 2 + 18446744073709551512#64) 8 = r 1)
    (slot : readLE heap (r 2 + 18446744073709551600#64) 8 = pool i)
    (arg : readLE heap (r 2 + 8#64) 8 = r 10) :
    Leads G.p G.lib ⟨0x23268#64, u, heap⟩
      (Returned G ⟨btcdRV64ArenaGrowBase, r, m⟩
        [(r 2 + 8#64, 16), (r 10, 72), (s.array, 8 * s.room)] (climb G s.size) fun _ heap =>
          Grown G m (r 10) s n heap) := by
  have own := gl.channel_own i few
  have shown := gl.channel_shown i few
  have budget := climb_step (G := G) few larger
  unfold chunkCost at budget
  go_rest 104
  have prior := now
  replace now := prior
  go_call pools.receive S _ _ i few with q heap₁ got
  go_run
  by_cases none : q 10 &&& 255#64 = 0#64
  · rw [ite_eq_left none]
    clear prior got
    go_run
    go_call pools.get S _ _ i few with q₂ heap₂ ⟨type, c, ⟨chunk, box, data, five⟩, at_⟩
    rw [chunkType] at type
    go_run 150
    have size := chunk.size
    rw [← size] at budget
    refine leads_growMid rt msg tables jumps code ready (k := climb G s.size - (G.fee + 2 * c.size))
      ?_ (by omega) (arena.same ?_ ?_)
      spill chunk (by omega) (by omega) ?_ ?_ ?_ five ?_ ?_ ?_ ?_ ?_ ?_
    · go_state
    all_goals rv_fact
  · rw [ite_eq_right none]
    obtain ⟨c, ⟨chunk, box, data, five⟩, at_⟩ := got none
    have was := prior
    replace now := now
    go_new
    clear prior
    go_run 150
    have size := chunk.size
    rw [← size] at budget
    refine leads_growMid rt msg tables jumps code ready (k := climb G s.size - (G.fee + 2 * c.size))
      ?_ (by omega) (arena.same ?_ ?_)
      spill chunk (by omega) (by omega) ?_ ?_ ?_ five ?_ ?_ ?_ ?_ ?_ ?_
    · go_state
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- X5 has the class of the new chunk. -/
theorem leads_growTake (rt : Runtime G) (msg : MessageLibrary G) (tables : DecodeTables G S)
    (pools : ScriptPools G pool) (gl : PoolGlobals G S pool) {s : Arena} {n i : Nat}
    {u : Nat → Word} {heap : Memory} (jumps : Linked G.p BtcdJumpsRV64.image heap)
    (code : Linked G.p BtcdDecodeRV64.image heap)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (r 10, 72), (s.array, 8 * s.room)] []
      (G.deep + 104) (climb G s.size))
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 16), (r 10, 72), (s.array, 8 * s.room)],
        climb G s.size, m⟩ (r 2 + 18446744073709551512#64) G.deep
      [(r 2 + 18446744073709551512#64, 104), (r 2 + 8#64, 16), (r 10, 72),
        (s.array, 8 * s.room)]
      [(r 2 + 18446744073709551512#64, 104), (r 2 + 8#64, 16), (r 10, 72),
        (s.array, 8 * s.room)] [] (climb G s.size) heap)
    (arena : ArenaAt G heap (r 10) s)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16)) (few : i < 4)
    (enough : n ≤ chunkSize i) (larger : s.size < chunkSize i)
    (u2 : u 2 = r 2 + 18446744073709551512#64) (u27 : u 27 = G.thread) (u10 : u 10 = r 10)
    (u8 : u 8 = BitVec.ofNat 64 (8 * i))
    (back : readLE heap (r 2 + 18446744073709551512#64) 8 = r 1) :
    Leads G.p G.lib ⟨btcdRV64ArenaGrowBase + 82#64, u, heap⟩
      (Returned G ⟨btcdRV64ArenaGrowBase, r, m⟩
        [(r 2 + 8#64, 16), (r 10, 72), (s.array, 8 * s.room)] (climb G s.size) fun _ heap =>
          Grown G m (r 10) s n heap) := by
  have own := gl.pools_own
  have shown := gl.pools_shown
  have at' := gl.pools i few
  have own' := gl.channel_own i few
  have shown' := gl.channel_shown i few
  have budget := climb_step (G := G) few larger
  unfold chunkCost at budget
  have self := arena.self
  go_rest 104
  interval_cases i <;>
    simp only [chunkSize, Nat.reduceMul, BitVec.reduceAdd, BitVec.add_zero] at at' u8 budget
  all_goals
    go_run
    refine leads_growReceive rt msg tables pools gl jumps code ready ?_ (arena.same ?_ ?_) spill
      (by decide) enough larger ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · go_state
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Decode
