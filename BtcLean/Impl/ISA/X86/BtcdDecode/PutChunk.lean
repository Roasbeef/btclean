import BtcLean.Impl.ISA.BlockImages.BtcdDecodeAMD64
import BtcLean.Impl.ISA.X86.BtcdDecode.GoGive
import BtcLean.Impl.ISA.X86.BtcdDecode.PoolGlobals
import BtcLean.Impl.ISA.X86.BtcdDecode.ScriptPools
import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # The function putScriptChunk of btcd on x86-64

  The function returns a chunk to the pool of its size.

  Checked claims:

  * `leads_putChunk`: the function gives the chunk away.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given Off Now Pool)
open BtcLean.Impl.ISA.RV64.Decode (Chunk ChunkAt chunkSize outside_both)
open BtcLean.Impl.ISA.X86.Go Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}
  {pool : Nat → Word}

set_option maxRecDepth 65536 in
/-- The function found the class. It is about to call `selectnbsend`. -/
private theorem leads_putFound (pools : ScriptPools G pool) (gl : PoolGlobals G S pool)
    {c : Chunk} {i : Nat} {u : Nat → Word} {heap : Memory} {g : Flags}
    (code : Linked G.p BtcdDecodeAMD64.image heap)
    (ready : Ready G S r m ((r 4 + 8#64, 8) :: c.ranges) [] (G.deep + 88) (2 * G.fee))
    (now : Now G.base S ⟨r 4, (r 4 + 8#64, 8) :: c.ranges, 2 * G.fee, m⟩
      (r 4 + 18446744073709551528#64) G.deep
      [(r 4 + 18446744073709551528#64, 88), (r 4 + 8#64, 8), (c.box, 24), (c.data, c.size)]
      [(r 4 + 18446744073709551528#64, 88), (r 4 + 8#64, 8), (c.box, 24), (c.data, c.size),
        (r 4, 8)] [] (2 * G.fee) heap)
    (mid : Midway G 80 r m u heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8)) (chunk : ChunkAt G.base heap c i)
    (off : ∀ s ∈ c.ranges, Off G.base s)
    (chan : u 0 = readLE S.start (pool i) 8) (elem_at : u 3 = r 4 + 18446744073709551600#64)
    (slot : readLE heap (r 4 + 18446744073709551592#64) 8 = pool i)
    (elem : readLE heap (r 4 + 18446744073709551600#64) 8 = c.box)
    (arg : readLE heap (r 4 + 8#64) 8 = c.box) :
    Leads G.p G.lib ⟨btcdAMD64PutChunkBase + 109#64, u, g, heap, fs⟩
      (Gave G ⟨btcdAMD64PutChunkBase, r, f, m, fs⟩ [(r 4 + 8#64, 8)] c.ranges (2 * G.fee)
        fun _ _ => True) := by
  have shown := gl.channel_shown i chunk.few
  have own := gl.channel_own i chunk.few
  simp only [Chunk.ranges] at ready
  xgo_resume 80
  have both : Now G.base S ⟨r 4, (r 4 + 8#64, 8) :: c.ranges, 2 * G.fee, m⟩
      (r 4 + 18446744073709551528#64) G.deep
      ([(r 4 + 18446744073709551528#64, 88), (r 4 + 8#64, 8)] ++ c.ranges)
      ([(r 4 + 18446744073709551528#64, 88), (r 4 + 8#64, 8), (r 4, 8)] ++ c.ranges) []
      (2 * G.fee) heap := by
    simp only [Chunk.ranges, List.cons_append, List.nil_append]
    exact now.less (by region) (by region) (by region) le_rfl le_rfl
  have pool' := both.pool (by
    simp only [Chunk.ranges, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    exact ⟨by region, by region⟩)
  have now' := both.drop_pool
  xgo_run
  refine ((pools.send S _ _ _ fs c i ?ready ?chunk off own ?chan ?shown ?elem).frozen
    G.keep).bind fun t ⟨sent, frozen⟩ => ?_
  case ready =>
    simp only [Chunk.ranges] at both ⊢
    refine leads_ready both ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> xgo_side
  case chunk => exact chunk.same (by region)
  case chan => exact chan
  case shown => x_side
  case elem => x_fact
  simp only [Sent, ↓readPut, BitVec.add_assoc, addLiterals] at sent
  rcases sent with back' | back'
  · refine gives now' pool' (gs := []) (hs := c.ranges) (given' := c.ranges) (by simp)
      (back'.gave []) frozen (by region) (by x_side) (by region) (by region) (by region) (by omega)
      (by simp) (fun _ _ => id) (fun _ => outside_both) back (by simp) (by region)
      fun q g' heap' top same forward now still spares pool' bytes no frozen => ?_
    clear now' both
    x_transport frozen
    simp only [readMemory]
    xgo_run
    rw [ite_eq_left (by bv_decide -enums : BitVec.setWidth 8 (q 0) = 0#8)]
    xgo_run
    have at' := chunk.same (heap := heap') fun x hit => (bytes _ (.head _) x hit)
    rw [← List.append_nil c.ranges] at pool'
    xgo_give pool' [] pools.put S _ _ _ fs c i with q' heap'' done
    · exact at'.same (by region)
    · exact fun _ _ _ mem => nomatch mem
    · exact off
    · exact fun _ _ out => by rwa [List.append_nil]
    · exact fun _ out _ => out
    xgo_run
    refine Leads.mono ?_ fun _ h => Returned.gave h []
    xgo_return
  · refine gives now' (by simpa using pool' : Pool G.base S _ _ _ (c.ranges ++ []) heap)
      (gs := c.ranges) (hs := []) (given' := []) (fun _ _ _ mem => nomatch mem) back' frozen
      (by region) (by x_side) (by region) (by region) (by region) (by omega) off
      (fun _ _ => by simp) (fun _ => outside_both) back (by simp) (by region)
      fun q g' heap' top same forward now still spares pool' _ yes frozen => ?_
    clear now' both
    x_transport frozen
    simp only [readMemory]
    xgo_run
    rw [ite_eq_right (by bv_decide -enums : BitVec.setWidth 8 (q 0) ≠ 0#8)]
    xgo_run
    refine Leads.mono ?_ fun _ h => Returned.gave h []
    xgo_return

set_option maxRecDepth 65536 in
/-- The function gives the chunk at RAX away. -/
theorem leads_putChunk (pools : ScriptPools G pool) (gl : PoolGlobals G S pool)
    (code : Linked G.p BtcdDecodeAMD64.image m) {c : Chunk} {i : Nat}
    (ready : Ready G S r m ((r 4 + 8#64, 8) :: c.ranges) [] (G.deep + 88) (2 * G.fee))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8)) (chunk : ChunkAt G.base m c i)
    (off : ∀ s ∈ c.ranges, Off G.base s) (at_ : r 0 = c.box) :
    Leads G.p G.lib ⟨btcdAMD64PutChunkBase, r, f, m, fs⟩
      (Gave G ⟨btcdAMD64PutChunkBase, r, f, m, fs⟩ [(r 4 + 8#64, 8)] c.ranges (2 * G.fee)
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
  have box : Owned (reads G.p) (writes G.p) 8 (c.box, 24) := chunk.box
  simp only [Chunk.ranges] at ready off ⊢
  xgo_start 80
  interval_cases i <;>
    (simp only [chunkSize, Nat.reduceMul, BitVec.reduceAdd,
       BitVec.add_zero] at len at' size0 size1 size2 size3
     xgo_run 109
     refine leads_putFound pools gl (c := c) code ready (now.stores (by region)) ?_
       spill (chunk.same (by region)) off ?_ ?_ ?_ ?_ ?_
     · xgo_midway
     all_goals x_fact)

end BtcLean.Impl.ISA.X86.BtcdDecode
