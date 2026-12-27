import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.AttachHead
import BtcLean.Impl.ISA.RV64.Chain.DetachHead
import BtcLean.Impl.ISA.RV64.Chain.DetachSlots
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.VerifyParts
import BtcLean.Impl.ISA.RV64.Chain.VerifySite
import BtcLean.Impl.ISA.RV64.Chain.VerifySlots

/-!
  # btcd's verifyReorganizationValidity turns to the blocks to attach

  Checked claims:
  * `leads_verifyTurn`: behind the first loop, the second one starts with the first element of
    the other list.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t v p g : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e : Nat} {q : Nat → Word} {m : Memory}

/-- The second loop starts with the first element of the other list. -/
theorem leads_verifyTurn (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (parts : Linked G.p VerifyPart.image m)
    (site : VerifySite G S H g J) (slots : VerifySlots H.sp H.b p J m)
    (run : HoldRun G V C S H (verifyFrame H.sp J) n s t l W c depth e q m)
    (some : J.ws ≠ []) (head : DetachHead J J.vs.length q) :
    Leads G.p G.lib ⟨0x2ddf98#64, q, m⟩ fun o => o.pc = 0x2de3e8#64 ∧ AttachHead J 0 o.regs ∧
      HoldRun G V C S H (verifyFrame H.sp J) n s t l W c depth e o.regs o.mem ∧
        VerifySlots H.sp H.b p J o.mem ∧ DetachSlots H.sp J J.vs.length o.mem ∧
        Same (J.one, 8 * J.vs.length) m o.mem ∧ Same (J.two, 24 * J.vs.length) m o.mem := by
  obtain ⟨back, chain, down, up, view, room, three⟩ := slots
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨r₅, r₆, r₇, r₈, r₉, r₁₁, r₁₂⟩ := head
  have lists := lists.same fun r mem => run.quiet r (kept r mem)
  rw [lists.one.stop le_rfl] at r₅
  obtain ⟨first, full⟩ := lists.two.start some (by omega)
  have shown := lists.shown _ (.tail _ (.head _))
  have away := run.clear _ (kept _ (.tail _ (.head _)))
  hold_facts
  go_run
  go_run
  rw [ite_eq_right full]
  go_run 50
  refine .done ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, run.scratch lib coins ?_ ?_ ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals hold_side

end BtcLean.Impl.ISA.RV64.Chain
