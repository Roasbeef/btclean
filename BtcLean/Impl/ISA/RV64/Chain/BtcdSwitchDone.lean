import BtcLean.Impl.ISA.RV64.Chain.BtcdSwitchLogs
import BtcLean.Impl.ISA.RV64.Chain.ConnectHead
import BtcLean.Impl.ISA.RV64.Chain.HoldLine
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.SwitchSite
import BtcLean.Impl.ISA.RV64.Chain.SwitchSlots

/-!
  # btcd's reorganizeChain behind its loops

  Checked claims:
  * `leads_switchDone`: the function writes three log lines and returns without an error.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t x g p f back' t₁ o₁ f₁ : Word}
  {y₂ y₃ : BlockHeader} {l b : List BlockHeader} {W : Word → Word} {c : CoinState}
  {depth e : Nat} {q : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- The function writes three log lines and returns without an error. -/
theorem leads_switchDone (rt : Runtime G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (types : BtcdTypes S) (logs : LogTypes S)
    (logger : InfoLogger G S 0xa87720#64 t₁ o₁ f₁) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (parts : Linked G.p SwitchPart.image m) (deep : G.deep + 512 ≤ depth)
    (site : SwitchSite G S H g J) (slots : SwitchSlots H.sp back' H.b p t J m)
    (run : HoldRun G V C S H (switchFrame H.sp J) n s x l W c depth e q m)
    (head : ConnectHead J f x J.ws.length q) (slot : readLE m (H.sp + 160#64) 8 = f)
    (fork : f ≠ 0#64 → ∃ y₁ a, ChainAt G S f (y₁ :: a)) (old : ChainAt G S t (y₂ :: b))
    (tip : l = y₃ :: l.tail)
    (even : back'.toNat % 2 = 0) (cheap : 11 * G.fee ≤ e) :
    Leads G.p G.lib ⟨0x2dfeaa#64, q, m⟩ fun o => o.pc = back' ∧ o.regs 10 = 0#64 ∧
      o.regs 11 = 0#64 ∧ o.regs 2 = H.sp + 248#64 ∧ o.regs 27 = G.thread ∧ ∃ q',
        HoldRun G V C S H (switchFrame H.sp J) n s x l W c depth (e - 11 * G.fee) q' o.mem := by
  obtain ⟨back, chain', down, up, old', place, size₂, size, size₃, one, two, three⟩ := slots
  obtain ⟨store, cache, cache', high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨r₅, r₆, r₇, r₈⟩ := head
  rw [(lists.same fun r mem => run.quiet r (kept r mem)).two.stop le_rfl] at r₅
  have new := run.index.view.chain
  rw [tip] at new
  hold_facts
  go_run
  go_run
  by_cases zero : f = 0#64
  on_goal 1 => rw [ite_eq_left zero]
  on_goal 2 =>
    rw [ite_eq_right zero]
    obtain ⟨y₁, a, fork⟩ := fork zero
    hold_call (run.scratch lib coins ?_ ?_ ?_).stretch (rs := lineRanges H.sp)
      (ls := (H.sp, 248) :: lineRanges H.sp) lib coins ?_ ?_ ?_ fun now =>
        leads_switchForkLog rt jumps parts types logs logger deep now frame ?_ run.thread fork ?_
      with [q₁, heap] ⟨⟩
  all_goals
    hold_call (run.scratch lib coins ?_ ?_ ?_).stretch (rs := lineRanges H.sp)
      (ls := (H.sp, 248) :: lineRanges H.sp) lib coins ?_ ?_ ?_ fun now =>
        leads_switchOldLog rt jumps parts logs logger deep now frame ?_ run.thread old ?_
      with [q₂, heap] ⟨⟩
    hold_call (run.scratch lib coins ?_ ?_ ?_).stretch (rs := lineRanges H.sp)
      (ls := (H.sp, 248) :: lineRanges H.sp) lib coins ?_ ?_ ?_ fun now =>
        leads_switchNewLog rt jumps parts types logs logger deep now frame ?_ run.thread new ?_
      with [q₃, heap] ⟨⟩
    go_run
    rw [even_target _ even]
    refine .done ⟨rfl, rfl, rfl, ?_, ?_, q₃, run.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) ?_⟩
    all_goals hold_side
    exact run.thread

end BtcLean.Impl.ISA.RV64.Chain
