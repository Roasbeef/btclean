import BtcLean.Impl.ISA.RV64.Chain.BtcdTxMap
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockFirst
import BtcLean.Impl.ISA.X86.Chain.Go.BoxPool

/-!
  # The empty map in btcd's checkBlockSanity on x86-64

  Checked claims:
  * `leads_sanityMap`: the code in front of the loop over the ids makes a map
    without keys.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given SetView)
open BtcLean.Impl.ISA.RV64.Chain (zeros_of_words)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : SetView} {c : SanityCall} {more : List (Word × Nat)}
  {e : Nat} {r : Nat → Word} {m : Memory} {a fs : Word} {f : Flags}

/-- The parts of the frame with the map: its header and its group of slots. -/
abbrev mapRanges (a : Word) : List (Word × Nat) :=
  [(a + 18446744073709551560#64, 48), (a + 18446744073709551176#64, 272)]

set_option maxRecDepth 65536 in
/-- The function sets up the map and goes on at the loop over the transactions. -/
theorem leads_sanityMap {post : State → Prop} (lib : BlockLibrary G)
    (sets : SetLibrary G V) (room : SanityRoom G c)
    (st : SanityState G S c more (e + G.fee) r m) (slots_ : SanitySlots c a m)
    (next : ∀ q g heap, SanityState G S c more e q heap → SanitySlots c a heap →
      q 0 = BitVec.ofNat 64 0 →
      V.holds 0xa0fc20#64 heap (c.u 4 + 18446744073709551560#64) (mapRanges (c.u 4)) ∅ 0 →
      Leads G.p G.lib ⟨0x7ca5f2#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7ca48a#64, r, f, m, fs⟩ post := by
  sanity_open room st
  obtain ⟨one_slot, two_slot⟩ := slots_
  obtain ⟨u, start, writes_, cost, bs, txs, hs⟩ := c
  dsimp only [SanityCall.A, SanitySlots] at *
  xgo_run
  xgo_boxes lib.rand with q heap _
  xgo_run 1618
  refine next _ _ _ (by xsanity_state) ⟨by xtx_fact, by xtx_fact⟩ (by xtx_fact) ?_
  clear code sizes merkle sigOps header work time next still boxes
  refine sets.empty (k := 32) (g := 272) (d := u 4 + 18446744073709551176#64) (by decide)
    (by region) ?_ ?_ ?_ ?_ ?_
  · simp only [readMemory]
  · simp only [BitVec.add_assoc, addLiterals, readMemory]
  · refine zeros_of_words (n := 3) rfl fun i lt => ?_
    interval_cases i <;>
      simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, BitVec.add_zero, readMemory]
  · simp only [readMemory]
  · refine zeros_of_words (n := 33) rfl fun i lt => ?_
    interval_cases i <;>
      simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, BitVec.add_zero, readMemory]

end BtcLean.Impl.ISA.X86.Chain
