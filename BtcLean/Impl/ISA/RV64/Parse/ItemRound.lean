import BtcLean.Impl.ISA.RV64.Parse.ItemData

/-!
  # One round of Core's witness loop on RV64

  Checked claims:
  * `itemRound`: a round reads one item of the witness stack as the decoder of
    the specification does, or throws if the decoder refuses it.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h e f : Word}
  {size : Nat} {rest : List UInt8} {heap : Memory} {r u : Nat → Word}

/-- One round of the loop. -/
theorem itemRound (env : ParseHost p lib H cell kind v heap)
    (site : ReaderSite p r a b h size 4992 24) (spot : RowSpot H r a b h size 4992 24 e heap)
    (stackTaken : H.Owned heap (r 2 - 4992#64) 4992) (headerTaken : H.Owned heap h 24)
    (feed : StreamAt p H a b size rest heap) (pair : PairAt p H (r 10) a heap)
    (stop : readLE heap (h + 16#64) 8 = f) (more : f ≠ e)
    (left : Room H heap scriptRoom) (regs : ItemRegs r h u) (u21 : u 21 = e) :
    Leads p lib ⟨coreRV64ReadTxBase + 896#64, u, heap⟩
      (ItemDone p lib H cell kind v r a b h e size rest heap) := by
  refine (itemStart env site spot stackTaken headerTaken feed pair stop more left regs u21).bind
    fun t done => ?_
  obtain ⟨pc, u1, m1⟩ := t
  rcases done with ⟨x, tail, found, limit, at_, mid, blank, u10, u21⟩ | wrong
  swap
  · exact .done (.inr wrong)
  dsimp only at at_ mid blank u10 u21
  subst at_
  refine (itemGrow site spot stackTaken headerTaken left found limit mid blank u10 u21).bind
    fun t done => ?_
  rcases done with done | ⟨d, k, at_, opened⟩
  · exact .done done
  obtain ⟨pc, u2, m2⟩ := t
  dsimp only at at_ opened
  subst at_
  exact itemData site spot stackTaken headerTaken feed pair left found limit
    (feed.short.trans (by decide)) opened

end BtcLean.Impl.ISA.RV64.Parse
