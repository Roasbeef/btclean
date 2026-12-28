import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyAdd
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyCheck
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyDone
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyMerge
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyTimes

/-!
  # A block that fits in Core's `ConnectTip` on x86-64

  Checked claims:
  * `leads_applyFit`: after `ConnectBlock` accepts the block, the program returns true and the block
    is the new tip.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady ApplyCalls TipRun TipState TipReady
  TipTurns TipDoes
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang fs x y d e b t : Word}
  {c k z n : Nat} {m0 m : Memory} {r : Nat → Word} {g0 : Flags} {V : ChainView}
  {R ts : List (Word × Nat)}

/-- After `ConnectBlock` accepts a block, the program returns true and the block is the new tip. -/
theorem leads_applyFit
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (few : n ≤ units 128 + 7 * c) (real : b ≠ 0#64) :
    FitNext p lib H C K T fits fs r m k z V R ts e b t (n + 4 * c)
      (Handed H ⟨coreAMD64ConnectTipBase, r, g0, m, fs⟩
        (callStack 1048576 r :: (verdictParts T.verdict ts ++ nodeParts K V R)) fun q heap =>
          ∃ i' V' R' E', NodeStep (user p) H C.idle K (applyRoom c z) 1048576 V R
            (verdictParts T.verdict ts) (stackTop r) m
              (Connected p H K T.verdict ⟨k, true, z⟩ V fits e) q heap i' V' R' E') := by
  intro q g heap us q4 kept q15 passes state
  have room : units 128 + 33 * c + units (48 * (z + 1)) ≤ applyRoom c z := by
    unfold applyRoom
    omega
  refine leads_applyMerge entry state kept q4 q15 (by omega) fun q g heap q4 kept state => ?_
  refine leads_applyFlush entry state kept q4 rfl (by omega)
    fun q g heap us w q4 good kept state => ?_
  refine leads_applyPool entry state kept q4 rfl (by omega) fun q g heap j spent q4 kept state => ?_
  refine leads_applyTip entry state kept q4 rfl (by omega)
    fun q g heap W q4 kept active alike state => ?_
  refine leads_applyTimes entry state kept q4 (by omega) fun q g heap q4 kept state => ?_
  obtain ⟨xs, a, cap, size, trace, state⟩ := state.lend (B := B) entry
  have size : xs.length = z := size
  refine leads_addBlock entry state kept q4 trace real rfl rfl
    (by rw [size]; exact entry.short) (by rw [size]; omega)
    fun q g heap n' q4 q5 q13 df less state => ?_
  rw [size] at less
  replace state : ApplyState p lib H C K T fs r m V R ts
      { (⟨k, true, z⟩ : Stage) with news := z + 1 } 0#64 0#64 us ⟨W.active, none, none, []⟩ W
      (applyParts r) n' heap := by
    rw [active]
    exact state
  exact leads_applyDone entry (i := ⟨k, true, z⟩) state q4 q5 df (by omega)
    (by rw [q13]; exact good) passes active alike

end BtcLean.Impl.ISA.X86.Chain
