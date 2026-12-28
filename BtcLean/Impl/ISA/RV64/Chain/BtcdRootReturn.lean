import BtcLean.Impl.ISA.RV64.Chain.CalcFrame

/-!
  # The return of CalcMerkleRoot in btcd on RV64

  The function CalcMerkleRoot copies the result of the method calcMerkleRoot twice and
  returns it.

  Checked claims:
  * `leads_rootReturn`: the function returns the root of the method.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {bs : List Word}
  {txs : List Tx} {hs more writes : List (Word × Nat)} {cost k : Nat} {h : Hash256} {entry : Word}

set_option maxRecDepth 65536 in
/-- The end of the function CalcMerkleRoot. -/
theorem leads_rootReturn (st : CalcFrame G S u start writes cost bs txs hs more k m)
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (top : r 2 = u 2 + 18446744073709551464#64) (thread : r 27 = G.thread)
    (value : Symbolic.Bytes m (u 2 + 18446744073709551472#64) h.bytes) :
    Leads G.p G.lib ⟨0x2ece80#64, r, m⟩ (Returned G ⟨entry, u, start⟩ writes cost fun _ heap =>
      ∃ new, NewCaches G start hs bs txs new heap ∧ Symbolic.Bytes heap (u 2 + 8#64) h.bytes) := by
  obtain ⟨jumps, code, sizes, now, boxes, frame, args, back⟩ := st
  have still := now.world.still
  have skirts := now.skirts
  go_run 242
  go_copy one
  replace value := value.copy h.length_val.le copy
  clear copy
  go_run 324
  go_copy two
  replace value := value.copy h.length_val.le copy
  clear copy
  rename_i changes _
  have changes' : Changes [(u 2 + 18446744073709551464#64, 152), (u 2 + 8#64, 64)] m two := by
    region
  replace boxes := boxes.stores now.able (by region) changes'
  go_run
  go_return
  exact ⟨more, ⟨boxes.fresh, boxes.caches⟩, value⟩

end BtcLean.Impl.ISA.RV64.Chain
