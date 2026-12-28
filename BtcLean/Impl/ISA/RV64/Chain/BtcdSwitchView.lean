import BtcLean.Impl.ISA.BlockImages.BtcdIndexRV64
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.HoldCalls
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.HoldView
import BtcLean.Impl.ISA.RV64.Chain.SwitchHead
import BtcLean.Impl.ISA.RV64.Chain.SwitchParts
import BtcLean.Impl.ISA.RV64.Chain.SwitchSite
import BtcLean.Impl.ISA.RV64.Chain.SwitchSlots
import BtcLean.Impl.ISA.RV64.Chain.SwitchTypes
import BtcLean.Impl.ISA.RV64.Chain.VerifyResult

/-!
  # btcd's reorganizeChain creates a view

  Checked claims:
  * `leads_switchView`: the function keeps the results of verifyReorganizationValidity and
    creates a view of the coins. Then it starts with the first block to remove.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t g back : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e : Nat} {q : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- The function creates a view that shows the coins behind the best chain. -/
theorem leads_switchView (rt : Runtime G) (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (types : SwitchTypes S) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (code : Linked G.p BtcdIndexRV64.image m) (views : Linked G.p BtcdViewRV64.image m)
    (parts : Linked G.p SwitchPart.image m) (deep : G.deep + 512 ≤ depth)
    (site : SwitchSite G S H g J) (result : VerifyResult J q)
    (run : HoldRun G V C S H (switchFrame H.sp J) n s t l W c depth e q m)
    (saved : readLE m H.sp 8 = back) (chain : readLE m (H.sp + 256#64) 8 = H.b)
    (down : readLE m (H.sp + 264#64) 8 = J.down) (up : readLE m (H.sp + 272#64) 8 = J.up)
    (tip : l = (C.after c.chain).headers) (settled : c.ahead = none) (cheap : 2 * G.fee ≤ e) :
    Leads G.p G.lib ⟨0x2dfcc4#64, q, m⟩ fun o => o.pc = 0x2dfdb6#64 ∧ ∃ cs p,
      SwitchHead J p t 0 o.regs ∧ SwitchSlots H.sp back H.b p t J o.mem ∧
      HoldRun G V C S H (switchFrame H.sp J) n { s with coins := cs } t l W
          { c with view := Option.some (p, c.chain), inputs := none } depth (e - 2 * G.fee) o.regs
            o.mem ∧ Same (J.one, 8 * J.vs.length) m o.mem ∧
        Same (J.two, 24 * J.vs.length) m o.mem ∧ Same (J.three, 8 * J.ws.length) m o.mem := by
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉, nil⟩ := result
  obtain ⟨store, cache, cache', high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨shown₃, input₃, place₃, place₄, -, -⟩ := id run.site
  have type₁ : Within S.I (0x519b00#64, 48) := types.view.own
  have size₁ : readLE S.start 0x519b00#64 8 = 40#64 := types.view.read 0 8 40 (by decide)
  have flag := rt.flag
  have shownD := lists.shown _ (.head _)
  have base := run.index.view.chain
  obtain ⟨hd, rest, rfl⟩ := List.exists_cons_of_ne_nil run.index.some
  have node := base.1.shown
  have own := base.1.own
  hold_facts
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).tip lib coins views ?_ ?_ deep ?_ ?_
    with [q₀, heap] place
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).small lib coins ?_ ?_ ?_
    with [hs, q₁, heap] ⟨empty, guests⟩
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).object rt lib coins ?_ deep 40 8 ?_ ?_ (by decide) rfl
    rfl ?_ ?_ with [q₂, heap] ⟨own₄, zeros⟩
  go_run
  hold_meet 0x2dfd10 [5 ↦ q₁ 10, 10] with q₃ heap
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).tip lib coins views ?_ ?_ deep ?_ ?_
    with [q₄, heap] place'
  have now₁ := lists.same fun r mem => same_all guests.2
    (fun r mem => run.quiet r (List.mem_append_right _ mem)) r (kept r mem)
  have ends : readLE heap (J.down + 40#64) 8 = 0#64 ∧ 0#64 = cursor J.ds 0 ∨
      readLE heap J.down 8 = cursor J.ds 0 ∧ readLE heap (J.down + 40#64) 8 ≠ 0#64 := by
    by_cases none : J.vs = []
    · refine .inl ⟨?_, (now₁.one.stop (by rw [none]; exact le_rfl)).symm⟩
      rw [now₁.one.size, now₁.one.values.length_eq, none]
      rfl
    · exact .inr (now₁.one.start none (by omega))
  have awayD := run.clear _ (List.mem_append_right _ (kept _ (.head _)))
  have input := base.1.hash
  go_run 80
  go_copy final
  go_run
  rcases ends with ⟨full, start⟩ | ⟨start, full⟩
  on_goal 1 => rw [ite_eq_left full]
  on_goal 2 => rw [ite_eq_right full]
  all_goals
    go_run
    have mid := run
    have run := run.scratch lib coins (m' := final) (q' := q₄) (by hold_side) rfl rfl
    refine .done ⟨rfl, (q₂ 10, 40) :: (hs ++ s.coins), q₂ 10, ⟨?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ((run.scratch lib coins ?_ ?_ ?_).deposit guests (.head _) ?_).less (.refl _)
        (fun r mem => ⟨r, .tail _ mem, .refl⟩) ?_, ?_, ?_, ?_⟩
    all_goals hold_side
    have mine : (q₂ 10, 40) ∈ holdRanges H.i H.v ((q₂ 10, 40) :: switchFrame H.sp J) :=
      mem_ranges.mpr (.inr (.head _))
    refine coins.view run.coins settled (coins.empty_same empty fun r mem => run.quiet r
      (List.mem_append_left _ mem)) ?_ own₄ (fun y first k lt => ?_) (fun r mem => ?_)
      (fun r mem => ?_) fun r mem u at_ => ?_
    · simp only [readMemory]
    · obtain rfl : hd = y := Option.some.inj (by rw [← first, ← tip]; rfl)
      have lt' := lt
      rw [hd.hash.2] at lt'
      exact (copy k lt').trans ((mid.now.world.still _ (input.own _ (hits_offset lt))).trans
        (input.value k lt))
    · exact List.forall_mem_singleton.mpr (run.clear r (List.mem_append_left _ mem) _ mine)
    · exact (run.pool.away r (BestStore.coins_sub mem) _ (List.mem_append_left _ mine)).symm
    · exact (guests.1 r mem).2.2 u (List.mem_append_left _ (BestStore.coins_sub at_))

end BtcLean.Impl.ISA.RV64.Chain
