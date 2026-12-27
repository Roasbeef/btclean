import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyAdd
import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyCheck
import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyEnd
import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyFlush
import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyMerge
import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyShell
import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyTimes
import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyTip

/-!
  # A block that fits in Core's `ConnectTip` on RV64

  Checked claims:
  * `leads_applyFit`: after `ConnectBlock` accepts the block, the program returns true and the block
    is the new tip.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e b t : Word}
  {c k z n : Nat} {m0 m : Memory} {r : Nat → Word} {V : ChainView} {R ts : List (Word × Nat)}

/-- After `ConnectBlock` accepts the block, the program returns true and the block is the new tip.
    -/
theorem leads_applyFit
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (few : n ≤ units 168 + 7 * c) (real : b ≠ 0#64) :
    FitNext p lib H C K T fits cell r m m0 k z V R ts e b t (n + 5 * c)
      (Handed H ⟨coreRV64ConnectTipBase, r, m⟩
        (callStack 1048576 r :: (verdictParts T.verdict ts ++ nodeParts K V R)) fun q heap =>
          ∃ i' V' R' E', NodeStep p H C.idle K (applyRoom c z) 1048576 V R
            (verdictParts T.verdict ts) r m
              (Connected p H K T.verdict ⟨k, true, z⟩ V fits e) q heap i' V' R' E') := by
  intro u mid us regs view verdict passes state later
  have room : units 168 + 34 * c + units (48 * (z + 1)) ≤ applyRoom c z := by
    unfold applyRoom
    omega
  refine leads_applyMerge entry state later regs view verdict (by omega)
    fun u mid cs regs verdict shell state later => ?_
  refine leads_applyShell (o := 19) (start := coreRV64ConnectTipBase + 1660#64)
    (chunks := coreRV64ConnectTipBase + 1704#64) (rest := coreRV64ConnectTipBase + 1726#64)
    (nodes := coreRV64ConnectTipBase + 1734#64) entry (.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) state
      regs.1 shell fun q mid keeps state => ?_
  have later : Later p m0 mid := (state.base entry.ready.later).2
  have saves := keeps.1
  have own := keeps.2 rfl
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  replace regs : ApplyRegs K T cell r e b t q :=
    ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_keeps⟩
  replace verdict : q 21 = T.verdict := by rv_fact
  refine leads_applyFlush entry state later regs verdict rfl (by omega)
    fun u mid us regs good state later => ?_
  refine leads_applyPool entry state later regs rfl rfl (by omega)
    fun q mid j spent regs same state later => ?_
  refine leads_applyTip entry state later regs same rfl (by omega)
    fun q mid W regs same active alike state later => ?_
  refine leads_applyTimes entry state later regs same (by omega)
    fun q mid regs same state later => ?_
  obtain ⟨xs, a, cap, size, trace, state⟩ := state.lend (B := B) entry
  have size : xs.length = z := size
  refine leads_addBlock entry state later regs same trace real rfl rfl
    (by rw [size]; exact entry.short) (by rw [size]; omega) fun q mid n' regs less state => ?_
  rw [size] at less
  replace state : ApplyState p lib H C K T cell r m V R ts
      { (⟨k, true, z⟩ : Stage) with news := z + 1 } 0#64 0#64 us ⟨W.active, none, none, []⟩ W
      (applyParts r) n' mid := by
    rw [active]
    exact state
  exact leads_applyDone entry (i := ⟨k, true, z⟩) state regs (by omega) good passes active alike

end BtcLean.Impl.ISA.RV64.Chain
