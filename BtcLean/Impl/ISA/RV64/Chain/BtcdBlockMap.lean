import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockFirst
import BtcLean.Impl.ISA.RV64.Chain.BtcdTxMap

/-!
  # The empty map in btcd's checkBlockSanity on RV64

  The function looks for equal transaction ids with a map. The compiler has put
  the header of the map and its first group into the frame.

  Checked claims:
  * `leads_sanityMap`: the function sets up an empty map.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : SetView} {c : SanityCall} {more : List (Word × Nat)}
  {e : Nat} {r : Nat → Word} {m : Memory} {a : Word}

set_option maxRecDepth 65536 in
/-- The function sets up the map and goes on at the loop over the transactions. -/
theorem leads_sanityMap {post : Btcd.RiscV.State → Prop} (lib : BlockLibrary G)
    (gl : Globals G S) (sets : SetLibrary G V) (room : SanityRoom G c)
    (st : SanityState G S c more (e + G.fee) r m) (slots_ : SanitySlots c a m)
    (next : ∀ q heap, SanityState G S c more e q heap → SanitySlots c a heap → q 5 = a →
      q 6 = a → q 7 = BitVec.ofNat 64 0 →
      V.holds 0x4ec8a0#64 heap (c.sp + 528#64) [(c.sp + 528#64, 48), (c.sp + 144#64, 272)] ∅ 0 →
      Leads G.p G.lib ⟨0x2fa81e#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2fa700#64, r, m⟩ post := by
  obtain ⟨now, boxes, ⟨jumps, code, sizes, merkle, sigOps, header, work, time⟩, top, thread, back,
    self, msg⟩ := st
  obtain ⟨one_slot, two_slot⟩ := slots_
  have frame := room.frame
  have still := now.world.still
  have skirts := now.skirts
  have limits : Within S.I (0x5e2ae8#64, 1200) := gl.limits.own
  have limits' : Shown G.p.readable 8 (0x5e2ae8#64, 1200) := gl.limitsShown
  have ctrl : readLE S.start 0x5e2b70#64 8 = 0x8080808080808080#64 :=
    gl.limits.read 136 8 0x8080808080808080 (by decide)
  go_run
  rw [ite_eq_right (by simp)]
  go_run
  rw [ite_eq_right (by simp)]
  go_run
  rw [ite_eq_right (by simp)]
  go_run
  go_boxes lib.rand with q heap _
  go_run 1294
  refine next _ _ (by sanity_state) ⟨by tx_fact, by tx_fact⟩ (by tx_fact) (by tx_fact) (by tx_fact)
    ?_
  clear jumps code sizes merkle sigOps header work time next still boxes
  refine sets.empty (k := 32) (g := 272) (d := c.sp + 144#64) (by decide) (by region) ?_ ?_ ?_
    ?_ ?_
  · simp only [readMemory]
  · simp only [BitVec.add_assoc, addLiterals, readMemory]
  · refine zeros_of_words (n := 3) rfl fun i lt => ?_
    interval_cases i <;>
      simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, BitVec.add_zero, readMemory]
  · simp only [readMemory]
  · refine zeros_of_words (n := 33) rfl fun i lt => ?_
    interval_cases i <;>
      simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, BitVec.add_zero, readMemory]

end BtcLean.Impl.ISA.RV64.Chain
