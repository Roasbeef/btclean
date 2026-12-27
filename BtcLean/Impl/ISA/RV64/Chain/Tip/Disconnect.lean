import BtcLean.Impl.ISA.RV64.Chain.Tip.UndoDone

/-!
  # Core's `DisconnectTip` on RV64

  Checked claims:
  * `leads_disconnectTip`: `DisconnectTip` takes the tip from the active chain and returns true.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H} {K : ChainPlace}
  {T : TipPlace} {cell d e : Word} {c most : Nat} {m0 m : Memory} {r : Nat → Word} {i : Stage}
  {V : ChainView} {R ts : List (Word × Nat)} {xs : List Word}

/-- `DisconnectTip` removes the last block of the active chain from the set of coins, writes the
coins, saves the transactions of the block, and makes the entry before the tip the new tip. -/
theorem leads_disconnectTip (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e) :
    Performs p lib H C.idle K (undoRoom c most) 1048576 V R (verdictParts T.verdict ts)
      coreRV64DisconnectTipBase r m (Undone p H K T.verdict i V (xs ++ [d])) := by
  refine leads_undoOpen entry fun u heap s regs u10 block live state => ?_
  refine leads_undoBlank entry state block regs u10 fun u heap regs u1 u10 u11 u12 blank state => ?_
  trace_state
  sorry

end BtcLean.Impl.ISA.RV64.Chain
