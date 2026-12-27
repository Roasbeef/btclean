import BtcLean.Impl.ISA.BlockImages.BtcdIndexRV64
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.DetachHead
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.HoldView
import BtcLean.Impl.ISA.RV64.Chain.RoomSlots
import BtcLean.Impl.ISA.RV64.Chain.StartSlots
import BtcLean.Impl.ISA.RV64.Chain.SwitchTypes
import BtcLean.Impl.ISA.RV64.Chain.VerifyParts
import BtcLean.Impl.ISA.RV64.Chain.VerifySite
import BtcLean.Impl.ISA.RV64.Chain.VerifySlots

/-!
  # btcd's verifyReorganizationValidity creates a view

  Checked claims:
  * `leads_verifyView`: the function creates a view that shows the coins behind the best chain.
    Then it starts with the first block to detach.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t g : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e : Nat} {q : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- The function creates a view that shows the coins behind the best chain. -/
theorem leads_verifyView (rt : Runtime G) (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (types : SwitchTypes S) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (code : Linked G.p BtcdIndexRV64.image m) (parts : Linked G.p VerifyPart.image m)
    (deep : G.deep + 512 ≤ depth)
    (site : VerifySite G S H g J) (some : J.vs ≠ [])
    (run : HoldRun G V C S H (verifyFrame H.sp J) n s t l W c depth e q m)
    (slots : StartSlots H.sp J.back H.b J.down J.up t m) (rooms : RoomSlots H.sp J m)
    (tip : l = (C.after c.chain).headers) (settled : c.ahead = none) (cheap : 2 * G.fee ≤ e) :
    Leads G.p G.lib ⟨0x2dded4#64, q, m⟩ fun o => o.pc = 0x2ddf98#64 ∧ DetachHead J 0 o.regs ∧
      ∃ cs p, HoldRun G V C S H (verifyFrame H.sp J) n { s with coins := cs } t l W
          { c with view := Option.some (p, c.chain), inputs := none } depth (e - 2 * G.fee) o.regs
            o.mem ∧
        VerifySlots H.sp H.b p J o.mem := by
  obtain ⟨back, chain, down, up, place⟩ := slots
  obtain ⟨room₁, room₂, room₃, one, two, three⟩ := rooms
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  have type₁ : Within S.I (0x508b00#64, 48) := types.view.own
  have size₁ : readLE S.start 0x508b00#64 8 = 40#64 := types.view.read 0 8 40 (by decide)
  have flag := rt.flag
  have shownD := lists.shown _ (.head _)
  have base := run.index.view.chain
  obtain ⟨hd, rest, rfl⟩ := List.exists_cons_of_ne_nil run.index.some
  have node := base.1.shown
  have own := base.1.own
  hold_facts
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).small lib coins ?_ ?_ ?_
    with [hs, q₁, heap] ⟨empty, guests⟩
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).object rt lib coins ?_ deep 40 8 ?_ ?_ (by decide) rfl
    rfl ?_ ?_ with [q₂, heap] ⟨own₄, zeros⟩
  go_run
  hold_meet 0x2ddf04 [5 ↦ q₁ 10, 10] with q₃ heap
  have now₁ := lists.same fun r mem => same_all guests.2
    (fun r mem => run.quiet r (List.mem_append_right _ mem)) r (kept r mem)
  obtain ⟨start, full⟩ := now₁.one.start some (by omega)
  have awayD := run.clear _ (List.mem_append_right _ (kept _ (.head _)))
  have input := base.1.hash
  go_run 142
  go_copy final
  go_run
  rw [ite_eq_right full]
  go_run
  have mid := run.scratch lib coins (q' := q₃) (m' := Btcd.RiscV.storeLE 8 heap (q₂ 10) (q₁ 10))
    (by hold_side) rfl rfl
  have run := run.scratch lib coins (m' := final) (q' := q₃) (by hold_side) rfl rfl
  refine .done ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (q₂ 10, 40) :: (hs ++ s.coins), q₂ 10,
    ((run.scratch lib coins ?_ ?_ ?_).deposit guests (.head _) ?_).less (.refl _)
      (fun r mem => ⟨r, .tail _ mem, .refl⟩) ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals hold_side
  have done := run.scratch lib coins (q' := q₃)
    (m' := Btcd.RiscV.storeLE 8 final (H.sp + 160#64) (q₂ 10)) (by hold_side) rfl rfl
  have mine : (q₂ 10, 40) ∈ holdRanges H.i H.v ((q₂ 10, 40) :: verifyFrame H.sp J) :=
    mem_ranges.mpr (.inr (.head _))
  refine coins.view done.coins settled (coins.empty_same empty fun r mem => done.quiet r
    (List.mem_append_left _ mem)) ?_ own₄ (fun y first k lt => ?_) (fun r mem => ?_)
    (fun r mem => ?_) fun r mem u at_ => ?_
  · simp only [readMemory]
  · obtain rfl : hd = y := Option.some.inj (by rw [← first, ← tip]; rfl)
    have lt' := lt
    rw [hd.hash.2] at lt'
    have apart : Apart (q₂ 10 + 8#64, 32) (H.sp + 160#64, 8) := by region
    refine Eq.trans (ite_eq_right fun hit => ?_) ((copy k lt').trans
      ((mid.now.world.still _ (input.own _ (hits_offset lt))).trans (input.value k lt)))
    exact apart _ (hits_offset lt') hit
  · refine List.forall_mem_singleton.mpr ?_
    exact done.clear r (List.mem_append_left _ mem) _ mine
  · exact (done.pool.away r (BestStore.coins_sub mem) _ (List.mem_append_left _ mine)).symm
  · exact (guests.1 r mem).2.2 u (List.mem_append_left _ (BestStore.coins_sub at_))

end BtcLean.Impl.ISA.RV64.Chain
