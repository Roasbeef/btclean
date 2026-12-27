import BtcLean.Impl.ISA.RV64.Chain.BtcdTxMap
import BtcLean.Impl.ISA.X86.Chain.Go.BlockLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.Globals
import BtcLean.Impl.ISA.X86.Chain.Go.SetCalls
import BtcLean.Impl.ISA.X86.Chain.TxState

/-!
  # The empty map in btcd's transaction check on x86-64

  CheckTransactionSanity sets up a small map in its frame: a header of 48 bytes
  and one group of eight slots. The seed is a random number.

  Checked claims:
  * `leads_txMap`: the code in front of the loop over the inputs makes a map
    without keys.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given SetView)
open BtcLean.Impl.ISA.RV64.Chain (zeros_of_words)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : SetView} {r r₀ : Nat → Word} {m m₀ : Memory} {f : Flags}
  {fs : Word}

set_option maxRecDepth 65536 in
/-- The function sets up the map and goes on at the loop over the inputs. -/
theorem leads_txMap {post : State → Prop} {a : Word} {e cost : Nat} (lib : BlockLibrary G)
    (sets : SetLibrary G V)
    (ready : Ready G S r₀ m₀ [(r₀ 4 + 8#64, 8)] [] (G.deep + 592) cost)
    (shown : Shown (reads G.p) 8 (a, 64)) (within : Within S.I (a, 64)) {n : Nat}
    (len : readLE S.start (a + 16#64) 8 = BitVec.ofNat 64 n)
    (st : TxState G S r₀ m₀ cost a (e + G.fee) r m)
    (next : ∀ q g heap, q 0 = a → q 1 = S.data (a + 8#64) → q 2 = BitVec.ofNat 64 n → q 3 = 0#64 →
      readLE heap (r₀ 4 + 18446744073709551408#64) 8 = BitVec.ofNat 64 n →
      readLE heap (r₀ 4 + 18446744073709551600#64) 8 = S.data (a + 8#64) →
      V.holds 0x9ffb60#64 heap (r₀ 4 + 18446744073709551432#64)
        [(r₀ 4 + 18446744073709551432#64, 48), (r₀ 4 + 18446744073709551072#64, 328)] ∅ 0 →
      TxState G S r₀ m₀ cost a e q heap →
      Leads G.p G.lib ⟨0x7c1dca#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c1cf8#64, r, f, m, fs⟩ post := by
  obtain ⟨now, code, mid, own, arg⟩ := st
  xgo_resume 584
  xgo_run
  xgo_call lib.rand with q heap _
  xgo_run 1354
  refine next _ _ _ (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact)
    (by xtx_fact) ?_ (by xtx_state)
  clear code next still
  refine sets.empty (k := 36) (g := 328) (d := r₀ 4 + 18446744073709551072#64) (by decide)
    (by region) ?_ ?_ ?_ ?_ ?_
  · simp only [readMemory]
  · simp only [BitVec.add_assoc, addLiterals, readMemory]
  · refine zeros_of_words (n := 3) rfl fun i lt => ?_
    interval_cases i <;>
      simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, BitVec.add_zero, readMemory]
  · simp only [readMemory]
  · refine zeros_of_words (n := 40) rfl fun i lt => ?_
    interval_cases i <;>
      simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, BitVec.add_zero, readMemory]

end BtcLean.Impl.ISA.X86.Chain
