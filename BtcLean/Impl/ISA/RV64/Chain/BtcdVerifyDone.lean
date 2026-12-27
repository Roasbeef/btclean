import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.AttachHead
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.VerifyParts
import BtcLean.Impl.ISA.RV64.Chain.VerifyResult
import BtcLean.Impl.ISA.RV64.Chain.VerifySite
import BtcLean.Impl.ISA.RV64.Chain.VerifySlots

/-!
  # btcd's verifyReorganizationValidity returns the loaded blocks

  Checked claims:
  * `leads_verifyDone`: behind the second loop, the function returns the three slices.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t p g : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e : Nat} {q : Nat → Word} {m : Memory}

/-- Behind the second loop, the function returns the three slices. -/
theorem leads_verifyDone (parts : Linked G.p VerifyPart.image m) (site : VerifySite G S H g J)
    (slots : VerifySlots H.sp H.b p J m)
    (run : HoldRun G V C S H (verifyFrame H.sp J) n s t l W c depth e q m)
    (head : AttachHead J J.ws.length q) (even : J.back.toNat % 2 = 0) :
    Leads G.p G.lib ⟨0x2de3e8#64, q, m⟩ fun o => o.pc = J.back ∧ o.mem = m ∧
      o.regs 2 = H.sp + 408#64 ∧ o.regs 27 = G.thread ∧ VerifyResult J o.regs := by
  obtain ⟨back, chain, down, up, view, room, three⟩ := slots
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨r₅, r₆, r₇, r₈, r₉, r₁₁, r₁₂, r₁₃, r₁₄, r₁₅⟩ := head
  rw [(lists.same fun r mem => run.quiet r (kept r mem)).two.stop le_rfl] at r₅
  have thread := run.thread
  hold_facts
  go_run
  go_run
  rw [even_target _ even]
  refine .done ⟨rfl, rfl, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals hold_side

end BtcLean.Impl.ISA.RV64.Chain
