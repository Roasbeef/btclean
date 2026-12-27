import BtcLean.Impl.ISA.X86.Chain.AttachHead
import BtcLean.Impl.ISA.X86.Chain.DetachHead
import BtcLean.Impl.ISA.X86.Chain.DetachSlots
import BtcLean.Impl.ISA.X86.Chain.HoldTactic
import BtcLean.Impl.ISA.X86.Chain.VerifyParts
import BtcLean.Impl.ISA.X86.Chain.VerifySite
import BtcLean.Impl.ISA.X86.Chain.VerifySlots

/-!
  # btcd's verifyReorganizationValidity turns to the blocks to attach on x86-64

  Checked claims:
  * `leads_verifyTurn`: behind the first loop, the second one starts with the first element of
    the other list.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t v p g fs : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e : Nat} {q : Nat → Word} {o : Flags} {m : Memory}

/-- The second loop starts with the first element of the other list. -/
theorem leads_verifyTurn (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (parts : Linked G.p VerifyPart.image m)
    (site : VerifySite G S H g J) (slots : VerifySlots H.sp H.b p J m)
    (run : HoldRun G V C S H (verifyFrame H.sp J) n s t l W c depth e q m)
    (some : J.ws ≠ []) (head : DetachHead J J.vs.length q) :
    Leads G.p G.lib ⟨0x7a67c7#64, q, o, m, fs⟩ fun out => out.pc = 0x7a6e41#64 ∧ out.fsBase = fs ∧
      AttachHead J 0 out.regs ∧
      HoldRun G V C S H (verifyFrame H.sp J) n s t l W c depth e out.regs out.mem ∧
        VerifySlots H.sp H.b p J out.mem ∧ DetachSlots H.sp J J.vs.length out.mem ∧
        Same (J.one, 8 * J.vs.length) m out.mem ∧ Same (J.two, 24 * J.vs.length) m out.mem := by
  obtain ⟨back, base, chain, down, up, view, room, three⟩ := slots
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨r₅, r₆, r₇, r₈, r₉, r₁₁, r₁₂⟩ := head
  have lists := lists.same fun r mem => run.quiet r (kept r mem)
  rw [lists.one.stop le_rfl] at r₅
  obtain ⟨first, full⟩ := lists.two.start some (by omega)
  have shown := lists.shown _ (.tail _ (.head _))
  have away := run.clear _ (kept _ (.tail _ (.head _)))
  xhold_facts
  xgo_run
  xgo_run
  rw [ite_eq_right full]
  xgo_run 108
  refine .done ⟨rfl, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, run.stores lib coins ?_ ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals xhold_side

end BtcLean.Impl.ISA.X86.Chain
