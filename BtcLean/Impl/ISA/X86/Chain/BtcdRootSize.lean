import BtcLean.Impl.ISA.BlockImages.BtcdMerkleAMD64
import BtcLean.Impl.ISA.X86.Chain.TxState

/-!
  # The size of btcd's merkle store on x86-64

  The function CalcMerkleRoot makes room for as many roots as the number of
  transactions has binary digits. The store can grow, so the proof needs only that the
  room is small.

  Checked claims:
  * `leads_rootSize`: the room is for at most 64 roots.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The number of the highest bit of a word. -/
theorem highest_lt (x : Word) : highest x < 64 := by
  unfold highest
  by_cases zero : x.toNat = 0
  · rw [zero, Nat.log2_zero]
    decide
  · exact (Nat.log2_lt zero).mpr x.isLt

set_option maxRecDepth 65536 in
/-- The code before the allocation of the roots. -/
theorem leads_rootSize {G : Program} {m start : Memory} {u r : Nat → Word} {f : Flags} {fs : Word}
    {post : State → Prop} (code : Linked G.p BtcdMerkleAMD64.image m)
    (mid : Midway G 152 u start r m)
    (next : ∀ q g cap, Midway G 152 u start q m → q 1 = BitVec.ofNat 64 cap → cap ≤ 64 →
      Leads G.p G.lib ⟨0x7b9bf0#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x7b9bcb#64, r, f, m, fs⟩ post := by
  obtain ⟨top_now, base_now, thread_now, low_now, high_now, forward_now, back, saved⟩ := mid
  xgo_run 112
  generalize r 3 + 18446744073709551615#64 = x
  have small := highest_lt x
  refine ⟨decide (x = 0#64), ?_, fun _ => ?_⟩
  · by_cases zero : x = 0#64
    · rw [ite_eq_left zero, decide_eq_true zero]
      rfl
    · rw [ite_eq_right zero, decide_eq_false zero]
      rfl
  by_cases none : r 3 = 0#64
  · rw [ite_eq_left none]
    exact next _ _ 0 (by xgo_midway) (by xtx_fact) (by omega)
  rw [ite_eq_right none]
  by_cases zero : x = 0#64
  · rw [ite_eq_left (decide_eq_true zero)]
    exact next _ _ 0 (by xgo_midway) (by simp only [↓readPut]; rfl) (by omega)
  · rw [ite_eq_right (by simpa using zero), ite_eq_right zero]
    exact next _ _ (highest x + 1) (by xgo_midway) (by xtx_fact) (by omega)

end BtcLean.Impl.ISA.X86.Chain
