import BtcLean.Impl.ISA.RV64.Chain.ConnectHead
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.SwitchHead
import BtcLean.Impl.ISA.RV64.Chain.SwitchParts
import BtcLean.Impl.ISA.RV64.Chain.SwitchSite
import BtcLean.Impl.ISA.RV64.Chain.SwitchSlots

/-!
  # btcd's reorganizeChain between its loops

  Checked claims:
  * `leads_switchFork`: the function keeps the node at the fork and goes to the first block to
    connect.
  * `leads_switchNoFork`: without a block to connect there is no fork.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t t' g p back' : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e : Nat} {q : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- The function keeps the node at the fork and goes to the first block to connect. -/
theorem leads_switchFork (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (parts : Linked G.p SwitchPart.image m)
    (site : SwitchSite G S H g J) (slots : SwitchSlots H.sp back' H.b p t J m)
    (run : HoldRun G V C S H (switchFrame H.sp J) n s t' l W c depth e q m) (some : J.ws ≠ [])
    (head : SwitchHead J p t' J.vs.length q) :
    Leads G.p G.lib ⟨0x2dd8de#64, q, m⟩ fun o => o.pc = 0x2dd9d2#64 ∧
      ConnectHead J t' t' 0 o.regs ∧
      HoldRun G V C S H (switchFrame H.sp J) n s t' l W c depth e o.regs o.mem ∧
      SwitchSlots H.sp back' H.b p t J o.mem ∧ readLE o.mem (H.sp + 160#64) 8 = t' ∧
      Same (J.three, 8 * J.ws.length) m o.mem := by
  obtain ⟨back, chain', down, up, old, place, size₂, size, size₃, one, two, three⟩ := slots
  obtain ⟨store, cache, cache', high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨r₅, r₆, r₇, r₁₀⟩ := head
  have shownL := lists.shown _ (.tail _ (.head _))
  have awayL := run.clear _ (kept _ (.tail _ (.head _)))
  have now₁ := lists.same fun r mem => run.quiet r (kept r mem)
  rw [now₁.one.stop le_rfl] at r₅
  obtain ⟨start, -⟩ := now₁.two.start some (by omega)
  have full : readLE m (J.up + 40#64) 8 = BitVec.ofNat 64 J.ws.length := by
    rw [now₁.two.size, now₁.two.values.length_eq]
  have pos := List.length_pos_iff.mpr some
  have more : ¬(BitVec.ofNat 64 J.ws.length).toInt ≤ 0 := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
    omega
  have full' : BitVec.ofNat 64 J.ws.length ≠ 0#64 := by bv_omega
  hold_facts
  go_run
  go_run
  rw [ite_eq_right more]
  go_run
  rw [ite_eq_right full']
  go_run
  refine .done ⟨rfl, ⟨?_, ?_, ?_, ?_⟩, run.scratch lib coins ?_ ?_ ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals hold_side

set_option maxRecDepth 65536 in
/-- Without a block to connect there is no fork. -/
theorem leads_switchNoFork (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (parts : Linked G.p SwitchPart.image m)
    (site : SwitchSite G S H g J) (slots : SwitchSlots H.sp back' H.b p t J m)
    (run : HoldRun G V C S H (switchFrame H.sp J) n s t' l W c depth e q m) (none : J.ws = [])
    (head : SwitchHead J p t' J.vs.length q) :
    Leads G.p G.lib ⟨0x2dd8de#64, q, m⟩ fun o => o.pc = 0x2dd9d2#64 ∧
      ConnectHead J 0#64 t' 0 o.regs ∧
      HoldRun G V C S H (switchFrame H.sp J) n s t' l W c depth e o.regs o.mem ∧
      SwitchSlots H.sp back' H.b p t J o.mem ∧ readLE o.mem (H.sp + 160#64) 8 = 0#64 := by
  obtain ⟨back, chain', down, up, old, place, size₂, size, size₃, one, two, three⟩ := slots
  obtain ⟨store, cache, cache', high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨r₅, r₆, r₇, r₁₀⟩ := head
  have shownL := lists.shown _ (.tail _ (.head _))
  have awayL := run.clear _ (kept _ (.tail _ (.head _)))
  have now₁ := lists.same fun r mem => run.quiet r (kept r mem)
  rw [now₁.one.stop le_rfl] at r₅
  have stop : cursor J.ls 0 = 0#64 := now₁.two.stop (by rw [none]; exact le_rfl)
  have full : readLE m (J.up + 40#64) 8 = 0#64 := by
    rw [now₁.two.size, now₁.two.values.length_eq, none]
    rfl
  hold_facts
  go_run
  go_run
  refine .done ⟨rfl, ⟨stop.symm, ?_, ?_, ?_⟩, run.scratch lib coins ?_ ?_ ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals hold_side

end BtcLean.Impl.ISA.RV64.Chain
