import BtcLean.Impl.ISA.X86.BtcdDecode.GrowMid
import Std.Tactic.BVDecide
import BtcLean.Impl.ISA.X86.BtcdDecode.PoolGlobals
import BtcLean.Impl.ISA.X86.BtcdDecode.ScriptPools

/-!
  # The new chunk in the function grow of btcd on x86-64

  The function knows the class of the chunk. It tries to receive a chunk from
  the channel of the class. If there is none, it calls `Pool.Get`.

  Checked claims:

  * `leads_growTake`: the script buffer has one more chunk.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given Now)
open BtcLean.Impl.ISA.RV64.Decode (Arena ArenaAt Chunk ChunkAt NewChunk Grown climb climb_step
  chunkCost chunkSize)
open BtcLean.Impl.ISA.X86.Go Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}
  {pool : Nat → Word} {a : Word}

set_option maxRecDepth 65536 in
/-- RDX has the address of a new chunk, from the channel or from `Pool.Get`. -/
private theorem leads_growTaken (rt : Runtime G) (msg : MessageLibrary G)
    (tables : DecodeTables G S) {s : Arena} {n i k : Nat} {c : Chunk} {u : Nat → Word}
    {g : Flags} {heap : Memory} (code : Linked G.p BtcdDecodeAMD64.image heap)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (a, 72), (s.array, 8 * s.room)] []
      (G.deep + 104) (climb G.base s.size))
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 16), (a, 72), (s.array, 8 * s.room)],
        climb G.base s.size, m⟩ (r 4 + 18446744073709551512#64) G.deep
      [(r 4 + 18446744073709551512#64, 104), (r 4 + 8#64, 16), (a, 72), (s.array, 8 * s.room),
        (c.box, 24), (c.data, c.size)]
      [(r 4 + 18446744073709551512#64, 104), (r 4 + 8#64, 16), (a, 72), (s.array, 8 * s.room),
        (r 4, 8), (c.box, 24), (c.data, c.size)] [(c.box, 24), (c.data, c.size)] k heap)
    (mid : Midway G 96 r m u heap) (budget : climb G.base c.size + (G.fee + 160) ≤ k)
    (arena : ArenaAt G.base heap a s) (chunk : ChunkAt G.base heap c i) (enough : n ≤ c.size)
    (larger : s.size < c.size)
    (far : Away (c.box, 24) [(r 4 - BitVec.ofNat 64 104, 104), (r 4 + 8#64, 16), (a, 72),
      (s.array, 8 * s.room), (r 4, 8)])
    (far' : Away (c.data, c.size) [(r 4 - BitVec.ofNat 64 104, 104), (r 4 + 8#64, 16), (a, 72),
      (s.array, 8 * s.room), (r 4, 8)])
    (five : Apart (c.box, 24) (c.data, c.size))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16)) (u2 : u 2 = c.box)
    (arg : readLE heap (r 4 + 8#64) 8 = a) :
    Leads G.p G.lib ⟨btcdAMD64ArenaGrowBase + 158#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ArenaGrowBase, r, f, m, fs⟩
        [(r 4 + 8#64, 16), (a, 72), (s.array, 8 * s.room)] (climb G.base s.size) fun _ heap =>
          Grown G.base m a s n heap) := by
  have apart : Apart (a, 72) (c.box, 24) := fun x one two => far (a, 72) (by simp) x two one
  have three : Apart (s.array, 8 * s.room) (c.box, 24) := fun x one two =>
    far (s.array, 8 * s.room) (by simp) x two one
  have four : Apart (s.array, 8 * s.room) (c.data, c.size) := fun x one two =>
    far' (s.array, 8 * s.room) (by simp) x two one
  have six : Apart (r 4 + 18446744073709551512#64, 104) (c.box, 24) := fun x one two =>
    far (r 4 - BitVec.ofNat 64 104, 104) (.head _) x two (by
      have frame : r 4 - BitVec.ofNat 64 104 = r 4 + 18446744073709551512#64 := by
        rw [BitVec.sub_eq_add_neg]
        rfl
      rw [frame]
      exact one)
  exact leads_growMid rt msg tables code ready now mid budget arena chunk enough larger apart
    three four five six spill u2 arg

set_option maxRecDepth 65536 in
/-- RCX has the class of the new chunk. -/
theorem leads_growTake (rt : Runtime G) (msg : MessageLibrary G) (tables : DecodeTables G S)
    (pools : ScriptPools G pool) (gl : PoolGlobals G S pool) {s : Arena} {n i : Nat}
    {u : Nat → Word} {g : Flags} {heap : Memory}
    (code : Linked G.p BtcdDecodeAMD64.image heap)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (a, 72), (s.array, 8 * s.room)] []
      (G.deep + 104) (climb G.base s.size))
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 16), (a, 72), (s.array, 8 * s.room)],
        climb G.base s.size, m⟩ (r 4 + 18446744073709551512#64) G.deep
      [(r 4 + 18446744073709551512#64, 104), (r 4 + 8#64, 16), (a, 72), (s.array, 8 * s.room)]
      [(r 4 + 18446744073709551512#64, 104), (r 4 + 8#64, 16), (a, 72), (s.array, 8 * s.room),
        (r 4, 8)] [] (climb G.base s.size) heap)
    (mid : Midway G 96 r m u heap) (arena : ArenaAt G.base heap a s)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16)) (few : i < 4)
    (enough : n ≤ chunkSize i) (larger : s.size < chunkSize i)
    (u0 : u 0 = a) (u1 : u 1 = BitVec.ofNat 64 i) :
    Leads G.p G.lib ⟨btcdAMD64ArenaGrowBase + 71#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ArenaGrowBase, r, f, m, fs⟩
        [(r 4 + 8#64, 16), (a, 72), (s.array, 8 * s.room)] (climb G.base s.size) fun _ heap =>
          Grown G.base m a s n heap) := by
  have own : Within S.I (0xfb2320#64, 32) := gl.pools_own
  have shown : Shown (reads G.p) 8 (0xfb2320#64, 32) := gl.pools_shown
  have tab := gl.pools i few
  have own' := gl.channel_own i few
  have shown' := gl.channel_shown i few
  have budget := climb_step (G := G.base) few larger
  unfold chunkCost at budget
  rw [show G.base.fee = G.fee from rfl] at budget
  have self : Owned (reads G.p) (writes G.p) 8 (a, 72) := arena.self
  rw [show BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 i <<< 3 from by
    rw [Nat.mul_comm]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq]] at tab
  xgo_resume 96
  xgo_run
  have prior := now
  replace now := prior
  xgo_call pools.receive S _ _ _ fs _ ?_ with q heap₁ got
  xgo_run
  by_cases none : BitVec.setWidth 8 (q 0) = 0#8
  · rw [ite_eq_left none]
    clear got
    xgo_run
    xgo_call pools.get S _ _ _ fs _ ?_ with q₂ heap₂ ⟨type, c, ⟨chunk, box, data, five⟩, at_⟩
    case refine_14 => omega
    xgo_run 158
    have size := chunk.size
    rw [← size] at budget
    have far := Ready.other ready now (n := 104) (by omega) (s := (c.box, 24)) (by simp)
    have far' := Ready.other ready now (n := 104) (by omega) (s := (c.data, c.size)) (by simp)
    refine leads_growTaken rt msg tables code ready
      (k := climb G.base s.size - (G.fee + 2 * c.size))
      (now.less (by region) (by region) (by region) le_rfl (by omega)) (by xgo_midway)
      (by omega) (arena.same (by region) (by region)) chunk (by omega) (by omega) far far' five
      spill ?_ ?_
    all_goals x_fact
  · rw [ite_eq_right none]
    have some : q 0 &&& 255#64 ≠ 0#64 := fun h => none (by bv_decide -enums)
    obtain ⟨c, ⟨chunk, box, data, five⟩, at_⟩ := got some
    have was := prior.stores (m' := storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 heap
      (r 4 + 8#64) a) (r 4 + 18446744073709551592#64) (pool i))
      (r 4 + 18446744073709551600#64) 0#64) (r 4 + 18446744073709551512#64) 7687346#64)
      (by region)
    replace now := now
    go_new
    clear prior
    xgo_run 158
    have size := chunk.size
    rw [← size] at budget
    have far := Ready.other ready now (n := 104) (by omega) (s := (c.box, 24)) (by simp)
    have far' := Ready.other ready now (n := 104) (by omega) (s := (c.data, c.size)) (by simp)
    refine leads_growTaken rt msg tables code ready (k := climb G.base s.size)
      (now.less (by region) (by region) (by region) le_rfl (by omega)) (by xgo_midway)
      (by omega) (arena.same (by region) (by region)) chunk (by omega) (by omega) far far' five
      spill ?_ ?_
    all_goals x_fact

end BtcLean.Impl.ISA.X86.BtcdDecode
