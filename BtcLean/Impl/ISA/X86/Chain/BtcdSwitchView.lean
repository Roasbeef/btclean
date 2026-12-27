import BtcLean.Impl.ISA.BlockImages.BtcdIndexAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdViewAMD64
import BtcLean.Impl.ISA.RV64.Chain.Go.CopyWords
import BtcLean.Impl.ISA.X86.Chain.HoldMemory
import BtcLean.Impl.ISA.X86.Chain.HoldRun
import BtcLean.Impl.ISA.X86.Chain.HoldTactic
import BtcLean.Impl.ISA.X86.Chain.HoldView
import BtcLean.Impl.ISA.X86.Chain.SwitchParts
import BtcLean.Impl.ISA.X86.Chain.SwitchSite
import BtcLean.Impl.ISA.X86.Chain.SwitchSlots
import BtcLean.Impl.ISA.RV64.Chain.VerifyPlace
import BtcLean.Impl.ISA.X86.Chain.SwitchHead
import BtcLean.Impl.ISA.X86.Chain.SwitchTypes
import BtcLean.Impl.ISA.X86.Chain.VerifyResult

/-!
  # btcd's reorganizeChain creates a view on x86-64

  Checked claims:
  * `leads_switchView`: the function keeps the results of verifyReorganizationValidity and
    creates a view of the coins. Then it starts with the first block to remove.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView copy_words cursor same_all)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {J : RV64.Chain.VerifyPlace} {n : List (Word × Nat)} {s : BestStore} {t g back base fs : Word}
  {l : List BlockHeader} {W : Word → Word} {c : CoinState} {depth e : Nat} {q : Nat → Word}
  {o : Flags} {m : Memory}

set_option maxRecDepth 65536 in
/-- The function creates a view that shows the coins behind the best chain. -/
theorem leads_switchView (rt : Runtime G) (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (types : SwitchTypes S) (views : Linked G.p BtcdViewAMD64.image m)
    (parts : Linked G.p SwitchPart.image m) (deep : G.deep + 512 ≤ depth)
    (site : SwitchSite G S H g J) (result : VerifyResult ⟨J, base⟩ q m)
    (run : HoldRun G V C S H (switchFrame H.sp J) n s t l W c depth e q m)
    (saved : readLE m (H.sp + 256#64) 8 = back) (saved' : readLE m (H.sp + 248#64) 8 = base)
    (chain : readLE m (H.sp + 264#64) 8 = H.b) (down : readLE m (H.sp + 272#64) 8 = J.down)
    (up : readLE m (H.sp + 280#64) 8 = J.up) (tip : l = (C.after c.chain).headers)
    (settled : c.ahead = none) (cheap : 2 * G.fee ≤ e) :
    Leads G.p G.lib ⟨0x7a5d37#64, q, o, m, fs⟩ fun x => x.pc = 0x7a5e49#64 ∧ x.fsBase = fs ∧
      ∃ cs p, SwitchHead J p t 0 x.regs ∧ SwitchSlots H.sp back base H.b p t J x.mem ∧
      HoldRun G V C S H (switchFrame H.sp J) n { s with coins := cs } t l W
          { c with view := Option.some (p, c.chain), inputs := none } depth (e - 2 * G.fee) x.regs
            x.mem ∧ Same (J.one, 8 * J.vs.length) m x.mem ∧
        Same (J.two, 24 * J.vs.length) m x.mem ∧ Same (J.three, 8 * J.ws.length) m x.mem := by
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉, nil⟩ := result
  obtain ⟨store, cache, cache', high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨shown₃, input₃, place₃, place₄, -, -⟩ := id run.site
  have type₁ : Within S.I (0xa301e0#64, 48) := types.view.own
  have size₁ : readLE S.start 0xa301e0#64 8 = 40#64 := types.view.read 0 8 40 (by decide)
  have flag := rt.flag
  have index : Shown (reads G.p) _ _ := shown₃
  have shownD := lists.shown _ (.head _)
  have best := run.index.view.chain
  obtain ⟨hd, rest, rfl⟩ := List.exists_cons_of_ne_nil run.index.some
  have node : Shown (reads G.p) _ _ := best.1.shown
  have own := best.1.own
  xhold_facts
  rw [top] at nil
  xgo_run
  xgo_run
  xhold_call (run.enter lib coins ?_ ?_ ?_).tip lib coins views ?_ ?_ deep ?_
    with [q₀, g₀, heap] place
  xgo_run
  xhold_call (run.enter lib coins ?_ ?_ ?_).small lib coins ?_ ?_
    with [hs, q₁, g₁, heap] ⟨empty, guests⟩
  xgo_run
  xhold_call (run.enter lib coins ?_ ?_ ?_).object rt lib coins ?_ deep 40 8 ?_ ?_ (by decide) rfl
    rfl ?_ with [q₂, g₂, heap] ⟨own₄, zeros⟩
  xgo_run
  xhold_meet 0x7a5dc8 [0 ↦ q₂ 0, 1 ↦ q₁ 0] with q₃ heap
  xgo_run
  xhold_call (run.enter lib coins ?_ ?_ ?_).tip lib coins views ?_ ?_ deep ?_
    with [q₄, g₄, heap] place'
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
  have input := best.1.hash
  xgo_run
  rcases ends with ⟨full, start⟩ | ⟨start, full⟩
  on_goal 1 => rw [ite_eq_left full]
  on_goal 2 => rw [ite_eq_right full]
  all_goals
    xgo_run
    have done := run.stores lib coins (q' := q₄)
      (m' := Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8
        heap (q₂ 0 + 8#64) (readLE S.start (t + 16#64) 8)) (q₂ 0 + 16#64)
          (readLE S.start (t + 24#64) 8)) (q₂ 0 + 24#64) (readLE S.start (t + 32#64) 8))
            (q₂ 0 + 32#64) (readLE S.start (t + 40#64) 8)) (by xhold_side) run.regs
    refine .done ⟨rfl, rfl, (q₂ 0, 40) :: (hs ++ s.coins), q₂ 0, ⟨?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ((run.stores lib coins ?_ ?_).deposit guests (.head _) ?_).less (.refl _)
        (fun r mem => ⟨r, .tail _ mem, .refl⟩) ?_, ?_, ?_, ?_⟩
    all_goals xhold_side
    have mine : (q₂ 0, 40) ∈ holdRanges H.i H.v ((q₂ 0, 40) :: switchFrame H.sp J) :=
      mem_ranges.mpr (.inr (.head _))
    refine coins.view done.coins settled (coins.empty_same empty fun r mem => done.quiet r
      (List.mem_append_left _ mem)) ?_ own₄ (fun y first k lt => ?_) (fun r mem => ?_)
      (fun r mem => ?_) fun r mem u at_ => ?_
    · simp only [readMemory]
    · obtain rfl : hd = y := Option.some.inj (by rw [← first, ← tip]; rfl)
      have lt' := lt
      rw [hd.hash.2] at lt'
      refine (copy_words (n := 4) (m := S.start) (b := t + 16#64) (fun j less => ?_) k lt').trans
        (input.value k lt)
      obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      all_goals simp only [readMemory, Nat.mul_zero, Nat.mul_one, Nat.reduceMul, BitVec.add_zero,
        BitVec.add_assoc, addLiterals]
    · refine List.forall_mem_singleton.mpr ?_
      exact done.clear r (List.mem_append_left _ mem) _ mine
    · exact (done.pool.away r (BestStore.coins_sub mem) _ (List.mem_append_left _ mine)).symm
    · exact (guests.1 r mem).2.2 u (List.mem_append_left _ (BestStore.coins_sub at_))

end BtcLean.Impl.ISA.X86.Chain
