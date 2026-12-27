import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Decode.GrowTake

/-!
  # The function grow of btcd on RV64

  The function takes a chunk of the smallest class that is larger than the
  current chunk and has room for `n` bytes.

  Checked claims:

  * `leads_grow`: the script buffer has one more chunk with room for `n` bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {pool : Nat → Word}

set_option maxRecDepth 65536 in
/-- X5 has the class that the function looks at. -/
private theorem leads_growLoop (rt : Runtime G) (msg : MessageLibrary G)
    (tables : DecodeTables G S) (pools : ScriptPools G pool) (gl : PoolGlobals G S pool)
    {s : Arena} {n : Nat} {heap : Memory} (jumps : Linked G.p BtcdJumpsRV64.image heap)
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
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16)) (few : n ≤ arenaLimit)
    (larger : s.size < arenaLimit)
    (back : readLE heap (r 2 + 18446744073709551512#64) 8 = r 1) :
    ∀ k i, i + k = 4 → ∀ u : Nat → Word, u 2 = r 2 + 18446744073709551512#64 →
      u 27 = G.thread → u 10 = r 10 → u 11 = BitVec.ofNat 64 n → u 5 = BitVec.ofNat 64 i →
      (k = 0 → False) →
      Leads G.p G.lib ⟨btcdRV64ArenaGrowBase + 42#64, u, heap⟩
        (Returned G ⟨btcdRV64ArenaGrowBase, r, m⟩
          [(r 2 + 8#64, 16), (r 10, 72), (s.array, 8 * s.room)] (climb G s.size) fun _ heap =>
            Grown G m (r 10) s n heap) := by
  have take (i : Nat) (few : i < 4) (enough : n ≤ chunkSize i) (larger : s.size < chunkSize i)
      (u : Nat → Word) (u2 : u 2 = r 2 + 18446744073709551512#64) (u27 : u 27 = G.thread)
      (u10 : u 10 = r 10) (u8 : u 8 = BitVec.ofNat 64 (8 * i)) :=
    leads_growTake rt msg tables pools gl jumps code ready now arena spill few enough larger
      u2 u27 u10 u8 back
  have own := gl.sizes_own
  have shown := gl.sizes_shown
  have size0 := gl.sizes 0 (by decide)
  have size1 := gl.sizes 1 (by decide)
  have size2 := gl.sizes 2 (by decide)
  have size3 := gl.sizes 3 (by decide)
  have len := arena.len
  have self := arena.self
  unfold arenaLimit at few larger
  simp only [chunkSize, Nat.reduceMul, BitVec.reduceAdd, BitVec.add_zero] at size0 size1 size2 size3
  intro k
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ _ no => (no rfl).elim
  | succ k ih =>
    intro i all u u2 u27 u10 u11 u5 _
    have low : i < 4 := by omega
    go_rest 104
    rcases Nat.lt_or_ge n (s.size + 1) with high | high <;> interval_cases i
    all_goals
      go_run
      first
        | rw [← BitVec.ofNat_add, ite_eq_left ((count_lt (by omega) (by omega)).mpr high)]
        | rw [← BitVec.ofNat_add, ite_eq_right ((count_lt (by omega) (by omega)).not.mpr
            (Nat.not_lt.mpr high))]
      go_run
      rw [toInt_small (by omega)]
      split_ifs with big
      · first
          | omega
          | (go_run 42
             refine ih _ (by omega) _ ?_ ?_ ?_ ?_ rfl (by omega) <;> rv_fact)
      · first
          | exact take 0 (by decide) (by simp only [chunkSize]; omega)
              (by simp only [chunkSize]; omega) _ (by rv_fact) (by rv_fact) (by rv_fact) rfl
          | exact take 1 (by decide) (by simp only [chunkSize]; omega)
              (by simp only [chunkSize]; omega) _ (by rv_fact) (by rv_fact) (by rv_fact) rfl
          | exact take 2 (by decide) (by simp only [chunkSize]; omega)
              (by simp only [chunkSize]; omega) _ (by rv_fact) (by rv_fact) (by rv_fact) rfl
          | exact take 3 (by decide) (by simp only [chunkSize]; omega)
              (by simp only [chunkSize]; omega) _ (by rv_fact) (by rv_fact) (by rv_fact) rfl

set_option maxRecDepth 65536 in
/-- The function adds a chunk to the script buffer at X10. X11 has `n`. -/
theorem leads_grow (rt : Runtime G) (msg : MessageLibrary G) (tables : DecodeTables G S)
    (pools : ScriptPools G pool) (gl : PoolGlobals G S pool) {s : Arena} {n : Nat}
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdDecodeRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (r 10, 72), (s.array, 8 * s.room)] []
      (G.deep + 104) (climb G s.size))
    (arena : ArenaAt G m (r 10) s)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16)) (arg : r 11 = BitVec.ofNat 64 n)
    (few : n ≤ arenaLimit) (larger : s.size < arenaLimit) :
    Leads G.p G.lib ⟨btcdRV64ArenaGrowBase, r, m⟩
      (Returned G ⟨btcdRV64ArenaGrowBase, r, m⟩
        [(r 2 + 8#64, 16), (r 10, 72), (s.array, 8 * s.room)] (climb G s.size) fun _ heap =>
          Grown G m (r 10) s n heap) := by
  have own := gl.sizes_own
  have shown := gl.sizes_shown
  have size0 := gl.sizes 0 (by decide)
  have size1 := gl.sizes 1 (by decide)
  have size2 := gl.sizes 2 (by decide)
  have size3 := gl.sizes 3 (by decide)
  have len := arena.len
  have self := arena.self
  unfold arenaLimit at few larger
  simp only [chunkSize, Nat.reduceMul, BitVec.reduceAdd, BitVec.add_zero] at size0 size1 size2 size3
  go_start 104
  go_run 42
  refine leads_growLoop rt msg tables pools gl jumps code ready ?_ (arena.same ?_ ?_) spill few
    larger ?_ 4 0 rfl _ ?_ ?_ ?_ ?_ rfl (by decide)
  · go_state
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Decode
