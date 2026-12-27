import BtcLean.Impl.ISA.X86.Chain.CalcFrame

/-!
  # The return of CalcMerkleRoot in btcd on x86-64

  The function CalcMerkleRoot copies the result of the method calcMerkleRoot twice and
  returns it.

  Checked claims:
  * `leads_rootReturn`: the function returns the root of the method.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Boxes NewCaches)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {bs : List Word}
  {txs : List Tx} {hs more writes_ : List (Word × Nat)} {cost k : Nat} {h : Hash256}
  {entry fs : Word} {f g : Flags}

set_option maxRecDepth 65536 in
/-- The end of the function CalcMerkleRoot. -/
theorem leads_rootReturn (st : CalcFrame G S u start writes_ cost bs txs hs more k r m)
    (value : Symbolic.Bytes m (u 4 + 18446744073709551464#64) h.bytes) :
    Leads G.p G.lib ⟨0x7b4ef6#64, r, f, m, fs⟩
      (Returned G ⟨entry, u, g, start, fs⟩ writes_ cost fun _ heap =>
        ∃ new, NewCaches G.base start hs bs txs new heap ∧
          Symbolic.Bytes heap (u 4 + 8#64) h.bytes) := by
  calc_open st
  xgo_run
  refine leads_have (fun heap => Boxes G.base S ⟨u 4, writes_, cost, start⟩
    (u 4 + 18446744073709551456#64) (calcRanges (u 4)) bs txs hs more heap)
    (boxes.stores now.able (by region) (by region)) fun boxes => ?_
  xgo_return
  exact ⟨more, ⟨boxes.fresh, boxes.caches⟩, by xgo_hash value with h.length_val⟩

end BtcLean.Impl.ISA.X86.Chain
