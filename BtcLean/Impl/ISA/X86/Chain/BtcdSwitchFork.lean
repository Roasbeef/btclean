import BtcLean.Impl.ISA.X86.Chain.ConnectHead
import BtcLean.Impl.ISA.X86.Chain.HoldMemory
import BtcLean.Impl.ISA.X86.Chain.HoldTactic
import BtcLean.Impl.ISA.X86.Chain.SwitchHead
import BtcLean.Impl.ISA.X86.Chain.SwitchParts
import BtcLean.Impl.ISA.X86.Chain.SwitchSite
import BtcLean.Impl.ISA.X86.Chain.SwitchSlots

/-!
  # The first block that btcd's reorganizeChain connects, on x86-64

  Checked claims:
  * `leads_switchFork`: the function keeps the node at the fork and goes to the first block to
    connect.
  * `leads_switchNoFork`: without a block to connect there is no fork.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView cursor)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {J : RV64.Chain.VerifyPlace} {n : List (Word × Nat)} {s : BestStore}
  {t t' g p back' base fs : Word} {l : List BlockHeader} {W : Word → Word} {c : CoinState}
  {depth e : Nat} {q : Nat → Word} {o : Flags} {m : Memory}

set_option maxRecDepth 65536 in
/-- The function keeps the node at the fork and goes to the first block to connect. -/
theorem leads_switchFork (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (parts : Linked G.p SwitchPart.image m) (site : SwitchSite G S H g J)
    (slots : SwitchSlots H.sp back' base H.b p t J m)
    (run : HoldRun G V C S H (switchFrame H.sp J) n s t' l W c depth e q m) (some : J.ws ≠ [])
    (head : SwitchHead J p t' J.vs.length q) :
    Leads G.p G.lib ⟨0x7a5e49#64, q, o, m, fs⟩ fun x => x.pc = 0x7a5fe0#64 ∧ x.fsBase = fs ∧
      ConnectHead J t' t' 0 x.regs ∧
      HoldRun G V C S H (switchFrame H.sp J) n s t' l W c depth e x.regs x.mem ∧
      SwitchSlots H.sp back' base H.b p t J x.mem ∧ readLE x.mem (H.sp + 160#64) 8 = t' ∧
      Same (J.three, 8 * J.ws.length) m x.mem := by
  obtain ⟨back, saved, chain', down, up, old, place, size₂, size, size₃, one, two, three⟩ := slots
  obtain ⟨store, cache, cache', high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨r₂, r₁, r₃, r₀⟩ := head
  have shownL := lists.shown _ (.tail _ (.head _))
  have awayL := run.clear _ (kept _ (.tail _ (.head _)))
  have now₁ := lists.same fun r mem => run.quiet r (kept r mem)
  rw [now₁.one.stop le_rfl] at r₂
  obtain ⟨start, -⟩ := now₁.two.start some (by omega)
  have full : readLE m (J.up + 40#64) 8 = BitVec.ofNat 64 J.ws.length := by
    rw [now₁.two.size, now₁.two.values.length_eq]
  have pos := List.length_pos_iff.mpr some
  have more : ¬(BitVec.ofNat 64 J.ws.length).toInt ≤ 0 := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
    omega
  have full' : BitVec.ofNat 64 J.ws.length ≠ 0#64 := by bv_omega
  xhold_facts
  xgo_run
  xgo_run
  rw [ite_eq_right more]
  xgo_run
  rw [ite_eq_right full']
  xgo_run
  refine .done ⟨rfl, rfl, ⟨?_, ?_, ?_, ?_⟩, run.stores lib coins ?_ ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals first
    | (hold_regs; done)
    | xhold_side

set_option maxRecDepth 65536 in
/-- Without a block to connect there is no fork. -/
theorem leads_switchNoFork (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (parts : Linked G.p SwitchPart.image m) (site : SwitchSite G S H g J)
    (slots : SwitchSlots H.sp back' base H.b p t J m)
    (run : HoldRun G V C S H (switchFrame H.sp J) n s t' l W c depth e q m) (none : J.ws = [])
    (head : SwitchHead J p t' J.vs.length q) :
    Leads G.p G.lib ⟨0x7a5e49#64, q, o, m, fs⟩ fun x => x.pc = 0x7a5fe0#64 ∧ x.fsBase = fs ∧
      ConnectHead J 0#64 t' 0 x.regs ∧
      HoldRun G V C S H (switchFrame H.sp J) n s t' l W c depth e x.regs x.mem ∧
      SwitchSlots H.sp back' base H.b p t J x.mem ∧ readLE x.mem (H.sp + 160#64) 8 = 0#64 := by
  obtain ⟨back, saved, chain', down, up, old, place, size₂, size, size₃, one, two, three⟩ := slots
  obtain ⟨store, cache, cache', high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨r₂, r₁, r₃, r₀⟩ := head
  have shownL := lists.shown _ (.tail _ (.head _))
  have awayL := run.clear _ (kept _ (.tail _ (.head _)))
  have now₁ := lists.same fun r mem => run.quiet r (kept r mem)
  rw [now₁.one.stop le_rfl] at r₂
  have stop : cursor J.ls 0 = 0#64 := now₁.two.stop (by rw [none]; exact le_rfl)
  have full : readLE m (J.up + 40#64) 8 = 0#64 := by
    rw [now₁.two.size, now₁.two.values.length_eq, none]
    rfl
  xhold_facts
  xgo_run
  xgo_run
  refine .done ⟨rfl, rfl, ⟨stop.symm, ?_, ?_, ?_⟩, run.stores lib coins ?_ ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals first
    | (hold_regs; done)
    | xhold_side

end BtcLean.Impl.ISA.X86.Chain
