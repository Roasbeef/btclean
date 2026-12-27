import BtcLean.Impl.ISA.BlockImages.BtcdDecodeRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.RV64.Decode.GoGive
import BtcLean.Impl.ISA.RV64.Decode.GoRest
import BtcLean.Impl.ISA.RV64.Decode.PoolGlobals
import BtcLean.Impl.ISA.RV64.Decode.ScriptPools

/-!
  # The function putScriptChunk of btcd on RV64

  The function looks for the class of a chunk by its size. Then it puts the chunk
  into the channel or into the pool of this class.

  Checked claims:

  * `leads_putChunk`: the function gives the chunk away.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {pool : Nat → Word}

set_option maxRecDepth 65536 in
/-- The function found the class. It is about to call `selectnbsend`. -/
private theorem leads_putFound (pools : ScriptPools G pool) (gl : PoolGlobals G S pool)
    {c : Chunk} {i : Nat} {u : Nat → Word} {heap : Memory}
    (code : Linked G.p BtcdDecodeRV64.image heap)
    (ready : Ready G S r m ((r 2 + 8#64, 8) :: c.ranges) [] (G.deep + 80) (2 * G.fee))
    (now : Now G S ⟨r 2, (r 2 + 8#64, 8) :: c.ranges, 2 * G.fee, m⟩
      (r 2 + 18446744073709551536#64) G.deep
      [(r 2 + 18446744073709551536#64, 80), (r 2 + 8#64, 8), (c.box, 24), (c.data, c.size)]
      [(r 2 + 18446744073709551536#64, 80), (r 2 + 8#64, 8), (c.box, 24), (c.data, c.size)] []
      (2 * G.fee) heap)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8)) (chunk : ChunkAt G heap c i)
    (off : ∀ s ∈ c.ranges, Off G s)
    (u1 : u 1 = 2738504#64) (u2 : u 2 = r 2 + 18446744073709551536#64) (u27 : u 27 = G.thread)
    (u10 : u 10 = readLE S.start (pool i) 8) (u11 : u 11 = r 2 + 18446744073709551608#64)
    (back : readLE heap (r 2 + 18446744073709551536#64) 8 = r 1)
    (slot : readLE heap (r 2 + 18446744073709551600#64) 8 = pool i)
    (elem : readLE heap (r 2 + 18446744073709551608#64) 8 = c.box)
    (arg : readLE heap (r 2 + 8#64) 8 = c.box) :
    Leads G.p G.lib ⟨0x23230#64, u, heap⟩
      (Gave G ⟨btcdRV64PutChunkBase, r, m⟩ [(r 2 + 8#64, 8)] c.ranges (2 * G.fee)
        fun _ _ => True) := by
  have shown := gl.channel_shown i chunk.few
  have own := gl.channel_own i chunk.few
  simp only [Chunk.ranges] at ready
  go_rest 80
  have both : Now G S _ _ _ ([(r 2 + 18446744073709551536#64, 80), (r 2 + 8#64, 8)] ++ c.ranges)
    ([(r 2 + 18446744073709551536#64, 80), (r 2 + 8#64, 8)] ++ c.ranges) [] _ heap := now
  have pool' := both.pool (by
    simp only [Chunk.ranges, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    exact ⟨by region, by region⟩)
  have now' := both.drop_pool
  refine ((pools.send S u heap c i ?_ chunk off own u10 ?_ ?_).frozen G.keep).bind
    fun t ⟨sent, frozen⟩ => ?_
  · simp only [Chunk.ranges, u2, u11]
    refine Now.ready now ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> go_side
  · rw [u11]
    region
  · rw [u11]
    exact elem
  simp only [u2, BitVec.add_assoc, addLiterals] at sent
  rcases sent with back' | back'
  · refine now'.gives (gs := []) (hs := c.ranges) (given' := c.ranges) pool' (by simp)
      (back'.gave []) frozen (by region) u2 u27 (by region) (by region) (by region) (by omega)
      (by simp) (fun _ _ => id) (fun _ => outside_both)
      fun q heap' top thread now still spares pool' same no frozen => ?_
    clear now' both
    rv_transport frozen
    rw [u1]
    go_run
    rw [ite_eq_left no]
    go_run
    have at' := chunk.same (same _ (.head _))
    rw [← List.append_nil c.ranges] at pool'
    go_give pool' [] pools.put S _ _ c i with q heap done
    · exact fun _ _ _ mem => nomatch mem
    · exact off
    · exact fun _ _ out => by rwa [List.append_nil]
    · exact fun _ out _ => out
    go_run
    refine Leads.mono ?_ fun _ h => Returned.gave h []
    go_return
  · refine now'.gives (gs := c.ranges) (hs := []) (given' := []) (by simpa using pool')
      (fun _ _ _ mem => nomatch mem) back' frozen (by region) u2 u27 (by region) (by region)
      (by region) (by omega) off (fun _ _ => by simp) (fun _ => outside_both)
      fun q heap' top thread now still spares _ _ yes frozen => ?_
    clear now' both
    rv_transport frozen
    rw [u1]
    go_run
    rw [ite_eq_right yes]
    go_run
    refine Leads.mono ?_ fun _ h => Returned.gave h []
    go_return

set_option maxRecDepth 65536 in
/-- The function gives the chunk at X10 away. -/
theorem leads_putChunk (pools : ScriptPools G pool) (gl : PoolGlobals G S pool)
    (code : Linked G.p BtcdDecodeRV64.image m) {c : Chunk} {i : Nat}
    (ready : Ready G S r m ((r 2 + 8#64, 8) :: c.ranges) [] (G.deep + 80) (2 * G.fee))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8)) (chunk : ChunkAt G m c i)
    (off : ∀ s ∈ c.ranges, Off G s) (at_ : r 10 = c.box) :
    Leads G.p G.lib ⟨btcdRV64PutChunkBase, r, m⟩
      (Gave G ⟨btcdRV64PutChunkBase, r, m⟩ [(r 2 + 8#64, 8)] c.ranges (2 * G.fee)
        fun _ _ => True) := by
  have few := chunk.few
  have own := gl.sizes_own
  have shown := gl.sizes_shown
  have size0 := gl.sizes 0 (by decide)
  have size1 := gl.sizes 1 (by decide)
  have size2 := gl.sizes 2 (by decide)
  have size3 := gl.sizes 3 (by decide)
  have own' := gl.pools_own
  have shown' := gl.pools_shown
  have at' := gl.pools i few
  have own'' := gl.channel_own i few
  have shown'' := gl.channel_shown i few
  have len := chunk.len.trans (congrArg (BitVec.ofNat 64) chunk.size)
  have size := chunk.size
  have box := chunk.box
  simp only [Chunk.ranges] at ready off ⊢
  go_start 80
  interval_cases i <;>
    (simp only [chunkSize, Nat.reduceMul, BitVec.reduceAdd,
       BitVec.add_zero] at len at' size0 size1 size2 size3
     go_run
     refine leads_putFound pools gl code ready (now.stores (by region))
       spill (chunk.same (by region)) off ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rv_fact)

end BtcLean.Impl.ISA.RV64.Decode
