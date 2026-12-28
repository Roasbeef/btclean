import BtcLean.Impl.ISA.X86.BtcdDecode.GrowTake
import BtcLean.Impl.ISA.X86.Chain.Go.Leaf

/-!
  # The function grow of btcd on x86-64

  The function takes a chunk of the smallest class that is larger than the
  current chunk and has room for `n` bytes.

  Checked claims:

  * `leads_grow`: the script buffer has one more chunk with room for `n` bytes.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given Now count_lt)
open BtcLean.Impl.ISA.RV64.Decode (Arena ArenaAt Grown climb chunkSize arenaLimit)
open BtcLean.Impl.ISA.X86.Go Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}
  {pool : Nat → Word}

set_option maxRecDepth 65536 in
/-- RCX has the class that the function looks at. -/
private theorem leads_growLoop (rt : Runtime G) (msg : MessageLibrary G)
    (tables : DecodeTables G S) (pools : ScriptPools G pool) (gl : PoolGlobals G S pool)
    {s : Arena} {n : Nat} {heap : Memory} (code : Linked G.p BtcdDecodeAMD64.image heap)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (r 0, 72), (s.array, 8 * s.room)] []
      (G.deep + 104) (climb G.base s.size))
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 16), (r 0, 72), (s.array, 8 * s.room)],
        climb G.base s.size, m⟩ (r 4 + 18446744073709551512#64) G.deep
      [(r 4 + 18446744073709551512#64, 104), (r 4 + 8#64, 16), (r 0, 72),
        (s.array, 8 * s.room)]
      [(r 4 + 18446744073709551512#64, 104), (r 4 + 8#64, 16), (r 0, 72),
        (s.array, 8 * s.room), (r 4, 8)] [] (climb G.base s.size) heap)
    (arena : ArenaAt G.base heap (r 0) s)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16)) (few : n ≤ 4194304)
    (larger : s.size < 4194304) :
    ∀ k i, i + k = 4 → (k = 0 → False) → ∀ (u : Nat → Word) (g : Flags),
      Midway G 96 r m u heap → u 0 = r 0 → u 3 = BitVec.ofNat 64 n → u 1 = BitVec.ofNat 64 i →
      Leads G.p G.lib ⟨btcdAMD64ArenaGrowBase + 28#64, u, g, heap, fs⟩
        (Returned G ⟨btcdAMD64ArenaGrowBase, r, f, m, fs⟩
          [(r 4 + 8#64, 16), (r 0, 72), (s.array, 8 * s.room)] (climb G.base s.size) fun _ heap =>
            Grown G.base m (r 0) s n heap) := by
  have own : Within S.I (0xf4ce40#64, 32) := gl.sizes_own
  have shown : Shown (reads G.p) 8 (0xf4ce40#64, 32) := gl.sizes_shown
  have size0 := gl.sizes 0 (by decide)
  have size1 := gl.sizes 1 (by decide)
  have size2 := gl.sizes 2 (by decide)
  have size3 := gl.sizes 3 (by decide)
  have len := arena.len
  have self : Owned (reads G.p) (writes G.p) 8 (r 0, 72) := arena.self
  simp only [chunkSize, Nat.reduceMul, BitVec.reduceAdd, BitVec.add_zero] at size0 size1 size2 size3
  intro k
  induction k with
  | zero => exact fun _ _ no => (no rfl).elim
  | succ k ih =>
    intro i all _ u g mid u0 u3 u1
    have low : i < 4 := by omega
    xgo_resume 96
    rcases Nat.lt_or_ge n (s.size + 1) with high | high <;> interval_cases i
    all_goals
      xgo_run
      rw [show BitVec.ofNat 64 s.size + 1#64 = BitVec.ofNat 64 (s.size + 1) from
        (BitVec.ofNat_add ..).symm]
      first
        | rw [ite_eq_left ((count_lt (by omega) (by omega)).mpr high)]
        | rw [ite_eq_right ((count_lt (by omega) (by omega)).not.mpr (Nat.not_lt.mpr high))]
      rw [toInt_small (by omega)]
      split_ifs with big
      · first
          | omega
          | (xgo_run 28
             refine ih 1 (by omega) (by omega) _ _ (by xgo_midway) ?_ ?_ ?_ <;> x_fact)
          | (xgo_run 28
             refine ih 2 (by omega) (by omega) _ _ (by xgo_midway) ?_ ?_ ?_ <;> x_fact)
          | (xgo_run 28
             refine ih 3 (by omega) (by omega) _ _ (by xgo_midway) ?_ ?_ ?_ <;> x_fact)
      · first
          | (refine leads_growTake rt msg tables pools gl code ready now (by xgo_midway) arena spill
              (i := 0) (by decide) (by simp only [chunkSize]; omega)
              (by simp only [chunkSize]; omega) ?_ ?_ <;> x_fact)
          | (refine leads_growTake rt msg tables pools gl code ready now (by xgo_midway) arena spill
              (i := 1) (by decide) (by simp only [chunkSize]; omega)
              (by simp only [chunkSize]; omega) ?_ ?_ <;> x_fact)
          | (refine leads_growTake rt msg tables pools gl code ready now (by xgo_midway) arena spill
              (i := 2) (by decide) (by simp only [chunkSize]; omega)
              (by simp only [chunkSize]; omega) ?_ ?_ <;> x_fact)
          | (refine leads_growTake rt msg tables pools gl code ready now (by xgo_midway) arena spill
              (i := 3) (by decide) (by simp only [chunkSize]; omega)
              (by simp only [chunkSize]; omega) ?_ ?_ <;> x_fact)

set_option maxRecDepth 65536 in
/-- The function adds a chunk to the script buffer at RAX. RBX has `n`. -/
theorem leads_grow (rt : Runtime G) (msg : MessageLibrary G) (tables : DecodeTables G S)
    (pools : ScriptPools G pool) (gl : PoolGlobals G S pool) {s : Arena} {n : Nat}
    (code : Linked G.p BtcdDecodeAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (r 0, 72), (s.array, 8 * s.room)] []
      (G.deep + 104) (climb G.base s.size))
    (arena : ArenaAt G.base m (r 0) s) (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (arg : r 3 = BitVec.ofNat 64 n) (few : n ≤ arenaLimit) (larger : s.size < arenaLimit) :
    Leads G.p G.lib ⟨btcdAMD64ArenaGrowBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ArenaGrowBase, r, f, m, fs⟩
        [(r 4 + 8#64, 16), (r 0, 72), (s.array, 8 * s.room)] (climb G.base s.size) fun _ heap =>
          Grown G.base m (r 0) s n heap) := by
  have own : Within S.I (0xf4ce40#64, 32) := gl.sizes_own
  have shown : Shown (reads G.p) 8 (0xf4ce40#64, 32) := gl.sizes_shown
  have size0 := gl.sizes 0 (by decide)
  have size1 := gl.sizes 1 (by decide)
  have size2 := gl.sizes 2 (by decide)
  have size3 := gl.sizes 3 (by decide)
  have len := arena.len
  have self : Owned (reads G.p) (writes G.p) 8 (r 0, 72) := arena.self
  unfold arenaLimit at few larger
  simp only [chunkSize, Nat.reduceMul, BitVec.reduceAdd, BitVec.add_zero] at size0 size1 size2 size3
  xgo_start 96
  xgo_run 28
  refine leads_growLoop rt msg tables pools gl code ready (now.stores (by region))
    (arena.same (by region) (by region)) spill few larger 4 0 rfl (by decide) _ _ (by xgo_midway)
    ?_ ?_ ?_
  all_goals x_fact

end BtcLean.Impl.ISA.X86.BtcdDecode
