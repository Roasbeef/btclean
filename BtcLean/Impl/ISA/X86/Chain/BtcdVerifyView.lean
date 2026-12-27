import BtcLean.Impl.ISA.BlockImages.BtcdIndexAMD64
import BtcLean.Impl.ISA.RV64.Chain.Go.CopyWords
import BtcLean.Impl.ISA.X86.Chain.DetachHead
import BtcLean.Impl.ISA.X86.Chain.HoldTactic
import BtcLean.Impl.ISA.X86.Chain.HoldView
import BtcLean.Impl.ISA.X86.Chain.RoomSlots
import BtcLean.Impl.ISA.X86.Chain.StartSlots
import BtcLean.Impl.ISA.X86.Chain.SwitchTypes
import BtcLean.Impl.ISA.X86.Chain.VerifyParts
import BtcLean.Impl.ISA.X86.Chain.VerifySite
import BtcLean.Impl.ISA.X86.Chain.VerifySlots

/-!
  # btcd's verifyReorganizationValidity creates a view on x86-64

  Checked claims:
  * `leads_verifyView`: the function creates a view that shows the coins behind the best chain.
    Then it starts with the first block to detach.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView copy_words same_all)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t g fs : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e : Nat} {q : Nat → Word} {o : Flags} {m : Memory}

set_option maxRecDepth 65536 in
/-- The function creates a view that shows the coins behind the best chain. -/
theorem leads_verifyView (rt : Runtime G) (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (types : SwitchTypes S)
    (code : Linked G.p BtcdIndexAMD64.image m) (parts : Linked G.p VerifyPart.image m)
    (deep : G.deep + 512 ≤ depth)
    (site : VerifySite G S H g J) (some : J.vs ≠ [])
    (run : HoldRun G V C S H (verifyFrame H.sp J) n s t l W c depth e q m)
    (slots : StartSlots H.sp J.back J.base H.b J.down J.up t m) (rooms : RoomSlots H.sp J m)
    (tip : l = (C.after c.chain).headers) (settled : c.ahead = none) (cheap : 2 * G.fee ≤ e) :
    Leads G.p G.lib ⟨0x7a66f4#64, q, o, m, fs⟩ fun x => x.pc = 0x7a67c7#64 ∧ x.fsBase = fs ∧
      DetachHead J 0 x.regs ∧
      ∃ cs p, HoldRun G V C S H (verifyFrame H.sp J) n { s with coins := cs } t l W
          { c with view := Option.some (p, c.chain), inputs := none } depth (e - 2 * G.fee) x.regs
            x.mem ∧
        VerifySlots H.sp H.b p J x.mem := by
  obtain ⟨back, base, chain, down, up, place⟩ := slots
  obtain ⟨room₁, room₂, room₃, one, two, three⟩ := rooms
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  have type₁ : Within S.I (0xa301e0#64, 48) := types.view.own
  have size₁ : readLE S.start 0xa301e0#64 8 = 40#64 := types.view.read 0 8 40 (by decide)
  have flag := rt.flag
  have shownD := lists.shown _ (.head _)
  have best := run.index.view.chain
  obtain ⟨hd, rest, rfl⟩ := List.exists_cons_of_ne_nil run.index.some
  have node : Shown (reads G.p) _ _ := best.1.shown
  have own := best.1.own
  hold_facts
  xgo_run
  hold_call (run.enter lib coins ?_ ?_ ?_).small lib coins ?_ ?_
    with [hs, q₁, g₁, heap] ⟨empty, guests⟩
  xgo_run
  hold_call (run.enter lib coins ?_ ?_ ?_).object rt lib coins ?_ deep 40 8 ?_ ?_ (by decide) rfl
    rfl ?_ with [q₂, g₂, heap] ⟨own₄, zeros⟩
  xgo_run
  hold_meet 0x7a6732 [2 ↦ q₁ 0, 0] with q₃ heap
  have now₁ := lists.same fun r mem => same_all guests.2
    (fun r mem => run.quiet r (List.mem_append_right _ mem)) r (kept r mem)
  obtain ⟨start, full⟩ := now₁.one.start some (by omega)
  have awayD := run.clear _ (List.mem_append_right _ (kept _ (.head _)))
  have input := best.1.hash
  xgo_run
  rw [ite_eq_right full]
  xgo_run
  refine .done ⟨rfl, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (q₂ 0, 40) :: (hs ++ s.coins), q₂ 0,
    ((run.stores lib coins ?_ ?_).deposit guests (.head _) ?_).less (.refl _)
      (fun r mem => ⟨r, .tail _ mem, .refl⟩) ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals hold_side
  have done := run.stores lib coins (q' := q₃)
    (m' := Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8
      (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 heap (q₂ 0) (q₁ 0)) (q₂ 0 + 8#64)
        (readLE S.start (t + 16#64) 8)) (q₂ 0 + 16#64) (readLE S.start (t + 24#64) 8))
          (q₂ 0 + 24#64) (readLE S.start (t + 32#64) 8)) (q₂ 0 + 32#64)
            (readLE S.start (t + 40#64) 8)) (H.sp + 152#64) (q₂ 0)) (by hold_side) (by hold_regs)
  have mine : (q₂ 0, 40) ∈ holdRanges H.i H.v ((q₂ 0, 40) :: verifyFrame H.sp J) :=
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
