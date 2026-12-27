import BtcLean.Impl.ISA.X86.Chain.AttachHead
import BtcLean.Impl.ISA.X86.Chain.HoldTactic
import BtcLean.Impl.ISA.X86.Chain.VerifyExit
import BtcLean.Impl.ISA.X86.Chain.VerifyParts
import BtcLean.Impl.ISA.X86.Chain.VerifyResult
import BtcLean.Impl.ISA.X86.Chain.VerifySite
import BtcLean.Impl.ISA.X86.Chain.VerifySlots

/-!
  # btcd's verifyReorganizationValidity returns the loaded blocks on x86-64

  Checked claims:
  * `leads_verifyDone`: behind the second loop, the function returns the three slices.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t p g fs : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e : Nat} {q : Nat → Word} {o : Flags} {m : Memory}

/-- Behind the second loop, the function returns the three slices. -/
theorem leads_verifyDone (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (parts : Linked G.p VerifyPart.image m) (site : VerifySite G S H g J)
    (slots : VerifySlots H.sp H.b p J m)
    (run : HoldRun G V C S H (verifyFrame H.sp J) n s t l W c depth e q m)
    (head : AttachHead J J.ws.length q) (low : Canonical J.back) :
    Leads G.p G.lib ⟨0x7a6e41#64, q, o, m, fs⟩ fun out => out.pc = J.back ∧ out.fsBase = fs ∧
      VerifyExit G H.sp J out.regs ∧ VerifyResult J out.regs out.mem ∧
      HoldRun G V C S H (verifyFrame H.sp J) n s t l W c depth e q out.mem ∧
        Same (J.one, 8 * J.vs.length) m out.mem ∧ Same (J.two, 24 * J.vs.length) m out.mem ∧
        Same (J.three, 8 * J.ws.length) m out.mem := by
  obtain ⟨back, base, chain, down, up, view, room, three⟩ := slots
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨r₅, r₆, r₇, r₈, r₉, r₁₁, r₁₂, r₁₃, r₁₄, r₁₅⟩ := head
  rw [(lists.same fun r mem => run.quiet r (kept r mem)).two.stop le_rfl] at r₅
  xhold_facts
  xgo_run
  xgo_run
  refine .done ⟨rfl, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    run.stores lib coins ?_ run.regs, ?_, ?_, ?_⟩
  all_goals xhold_side

end BtcLean.Impl.ISA.X86.Chain
