import BtcLean.Impl.ISA.X86.Chain.BtcdSwitchLogs
import BtcLean.Impl.ISA.X86.Chain.ConnectHead
import BtcLean.Impl.ISA.X86.Chain.HoldMemory
import BtcLean.Impl.ISA.X86.Chain.HoldTactic
import BtcLean.Impl.ISA.X86.Chain.SwitchSite
import BtcLean.Impl.ISA.X86.Chain.SwitchSlots

/-!
  # The end of btcd's reorganizeChain on x86-64

  Checked claims:
  * `leads_switchDone`: behind the last block to connect the function writes its log lines
    and returns without an error.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (ChainAt CoinState CoinView Given IndexView cursor)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {J : RV64.Chain.VerifyPlace} {n : List (Word × Nat)} {s : BestStore}
  {t x g p f back' base t₁ o₁ f₁ fs : Word} {y₂ y₃ : BlockHeader} {l b : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e : Nat} {q : Nat → Word} {o : Flags} {m : Memory}

set_option maxRecDepth 65536 in
/-- The function writes three log lines and returns without an error. -/
theorem leads_switchDone (rt : Runtime G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (types : BtcdTypes S) (logs : LogTypes S)
    (logger : InfoLogger G S 0xfb1620#64 t₁ o₁ f₁) (parts : Linked G.p SwitchPart.image m)
    (deep : G.deep + 512 ≤ depth) (site : SwitchSite G S H g J)
    (slots : SwitchSlots H.sp back' base H.b p t J m)
    (run : HoldRun G V C S H (switchFrame H.sp J) n s x l W c depth e q m)
    (head : ConnectHead J f x J.ws.length q) (slot : readLE m (H.sp + 160#64) 8 = f)
    (fork : f ≠ 0#64 → ∃ y₁ a, ChainAt G.base S f (y₁ :: a))
    (old : ChainAt G.base S t (y₂ :: b)) (tip : l = y₃ :: l.tail) (low : Canonical back')
    (cheap : 11 * G.fee ≤ e) :
    Leads G.p G.lib ⟨0x7a5fe0#64, q, o, m, fs⟩ fun out => out.pc = back' ∧ out.fsBase = fs ∧
      out.regs 0 = 0#64 ∧ out.regs 3 = 0#64 ∧ out.regs 5 = base ∧
      HoldRegs G (H.sp + 264#64) out.regs ∧ ∃ q',
        HoldRun G V C S H (switchFrame H.sp J) n s x l W c depth (e - 11 * G.fee) q' out.mem := by
  obtain ⟨back, saved, chain', down, up, old', place, size₂, size, size₃, one, two, three⟩ := slots
  obtain ⟨store, cache, cache', high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨r₂, r₁, r₃, r₀⟩ := head
  rw [(lists.same fun r mem => run.quiet r (kept r mem)).two.stop le_rfl] at r₂
  have new := run.index.view.chain
  rw [tip] at new
  xhold_facts
  xgo_run
  xgo_run 17
  by_cases zero : f = 0#64
  on_goal 1 => rw [ite_eq_left zero]
  on_goal 2 =>
    rw [ite_eq_right zero]
    obtain ⟨y₁, a, fork⟩ := fork zero
    xhold_call (run.stores lib coins ?_ ?_).stretch (rs := lineRanges H.sp)
      (ls := (H.sp, 256) :: lineRanges H.sp) lib coins ?_ ?_ ?_ fun now =>
        leads_switchForkLog rt parts types logs logger deep now run.high frame ?_ fork ?_
      with [q₁, g₁, heap] ⟨⟩
  all_goals
    xhold_call (run.stores lib coins ?_ ?_).stretch (rs := lineRanges H.sp)
      (ls := (H.sp, 256) :: lineRanges H.sp) lib coins ?_ ?_ ?_ fun now =>
        leads_switchOldLog rt parts logs logger deep now run.high frame ?_ old ?_
      with [q₂, g₂, heap] ⟨⟩
    xhold_call (run.stores lib coins ?_ ?_).stretch (rs := lineRanges H.sp)
      (ls := (H.sp, 256) :: lineRanges H.sp) lib coins ?_ ?_ ?_ fun now =>
        leads_switchNewLog rt parts types logs logger deep now run.high frame ?_ new ?_
      with [q₃, g₃, heap] ⟨⟩
    xgo_run
    refine .done ⟨rfl, rfl, ?_, ?_, ?_, ?_, q₃,
      run.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) (by omega)⟩
    all_goals first
      | (hold_regs; done)
      | xhold_side

end BtcLean.Impl.ISA.X86.Chain
