import BtcLean.Impl.ISA.BlockImages.BtcdDecodeAMD64
import BtcLean.Impl.ISA.RV64.Decode.ArenaRewind
import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # The loop of rewindSlow of btcd on x86-64 that looks for the largest chunk

  The sizes of the chunks grow, so the loop ends at the last one.

  Checked claims:

  * `leads_rewindFind`: the loop ends with the number of the last chunk.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given Now count_le)
open BtcLean.Impl.ISA.RV64.Decode (ArenaAt Arena Chunk ChunkAt arena_item)
open BtcLean.Impl.ISA.X86.Go Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word} {a : Word}

set_option maxRecDepth 65536 in
/-- The loop that looks for the largest chunk. RDX has the best number so far, and RCX has
the next one. At its end RDX has the number of the last chunk. -/
theorem leads_rewindFind {s : Arena} {heap : Memory} {post : State → Prop}
    {m₀ : Memory} {ws rs l w held : List (Word × Nat)} {cost cost' k : Nat}
    (code : Linked G.p BtcdDecodeAMD64.image heap)
    (ready : Ready G S r m₀ rs l (G.deep + 88 + 120) cost')
    (now : Now G.base S ⟨r 4, ws, cost, m⟩ (r 4 + 18446744073709551496#64) (G.deep + 88)
      w held [] k heap)
    (arena : ArenaAt G.base heap a s) (chunks : ∀ c ∈ s.chunks, ∃ i, ChunkAt G.base heap c i)
    (next : ∀ (u : Nat → Word) (g : Flags), Midway G 112 r m u heap → u 0 = a →
      u 2 = BitVec.ofNat 64 (s.chunks.length - 1) → u 8 = BitVec.ofNat 64 s.chunks.length →
      u 9 = s.array → Leads G.p G.lib ⟨btcdAMD64ArenaRewindBase + 103#64, u, g, heap, fs⟩ post) :
    ∀ n j, j + n = s.chunks.length → 0 < j → ∀ (u : Nat → Word) (g : Flags),
      Midway G 112 r m u heap → u 0 = a → u 1 = BitVec.ofNat 64 j →
      u 2 = BitVec.ofNat 64 (j - 1) →
      Leads G.p G.lib ⟨btcdAMD64ArenaRewindBase + 37#64, u, g, heap, fs⟩ post := by
  have self : Owned (reads G.p) (writes G.p) 8 (a, 72) := arena.self
  have slots : Owned (reads G.p) (writes G.p) 8 (s.array, 8 * s.room) := arena.slots
  have few := arena.few
  have fit := arena.fit
  have ptr := arena.ptr
  have count := arena.count
  have item := arena_item (G := G.base) arena
  intro n
  induction n with
  | zero =>
    intro j eq some u g mid u0 u1 u2
    xgo_resume 112
    xgo_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by omega))]
    refine next _ _ ?_ ?_ ?_ ?_ ?_
    · xgo_midway
    · x_fact
    · rw [← eq, Nat.add_zero]
      x_fact
    all_goals x_fact
  | succ n ih =>
    intro j eq some u g mid u0 u1 u2
    obtain ⟨part, own, at_⟩ := item j (by omega)
    obtain ⟨part', own', at'⟩ := item (j - 1) (by omega)
    obtain ⟨i, chunk⟩ := chunks _ (List.getElem_mem (show j < s.chunks.length by omega))
    obtain ⟨i', chunk'⟩ := chunks _ (List.getElem_mem (show j - 1 < s.chunks.length by omega))
    have box : Owned (reads G.p) (writes G.p) 8 (s.chunks[j].box, 24) := chunk.box
    have box' : Owned (reads G.p) (writes G.p) 8 (s.chunks[j - 1].box, 24) := chunk'.box
    have len := chunk.len
    have len' := chunk'.len
    have less := List.pairwise_iff_getElem.mp arena.climbs.1 (j - 1) j (by omega) (by omega)
      (by omega)
    rw [BitVec.add_comm] at at_ at'
    have small := chunk.size_le
    have small' := chunk'.size_le
    have nil : RV64.Span (reads G.p) (readLE heap (s.array + BitVec.ofNat 64 j <<< 3) 8) 1 := by
      rw [at_]
      region
    xgo_resume 112
    xgo_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    xgo_run
    rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
    xgo_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    xgo_run 37
    refine ih (j + 1) (by omega) (by omega) _ _ ?_ ?_ ?_ ?_
    · xgo_midway
    · x_fact
    · rw [BitVec.ofNat_add]
      x_fact
    · rw [Nat.add_sub_cancel]
      x_fact

end BtcLean.Impl.ISA.X86.BtcdDecode
