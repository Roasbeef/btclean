import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdViewRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.SwitchLists
import BtcLean.Impl.ISA.RV64.Chain.HoldCalls
import BtcLean.Impl.ISA.RV64.Chain.HoldFrame
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.StartSlots
import BtcLean.Impl.ISA.RV64.Chain.VerifyParts

/-!
  # btcd's verifyReorganizationValidity compares the ends of the two lists

  Checked claims:
  * `leads_verifyTip`: the first block to detach is the tip of the best chain, so the function
    goes on.
  * `leads_verifyFork`: both branches start behind the same block, so the function goes on.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n b : List (Word × Nat)} {s : BestStore} {t back sp D L v₀ v₁ w₀ : Word}
  {l r : List BlockHeader} {h₁ h₂ y : BlockHeader} {ds ls vs ws : List Word}
  {W : Word → Word} {c : CoinState} {depth d e : Nat} {q : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- The first block to detach is the tip of the best chain. -/
theorem leads_verifyTip (blocks : BlockLibrary G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (views : Linked G.p BtcdViewRV64.image m) (parts : Linked G.p VerifyPart.image m)
    (run : HoldRun G V C S H f n s t l W c depth e q m) (at_ : H.sp = sp + 408#64)
    (split : d + 408 ≤ depth) (deep : G.deep + 512 ≤ d) (use : Covered [(sp + 416#64, 24)] f)
    (leave : Covered b f) (far : ∀ r ∈ b, Away r [(sp + 416#64, 24)])
    (spill : Owned G.p.readable G.p.writable 8 (sp + 416#64, 24))
    (a₀ : q 10 = H.b) (a₁ : q 11 = D) (a₂ : q 12 = L)
    (lists : SwitchLists G m D L ds ls vs ws)
    (kept : ∀ r ∈ listRanges D L ds ls, r ∈ b ++ H.kept) (few : vs.length < 2 ^ 64)
    (first : vs.head? = some v₀) (tip : ChainAt G S v₀ l) :
    Leads G.p G.lib ⟨0x2ddcb0#64, q, m⟩ fun o => o.pc = 0x2dddba#64 ∧ o.regs 5 = D ∧
      HoldRun G V C S (H.inner sp b m) [(sp, 408), (sp + 416#64, 24)] n s t l W c d e o.regs
        o.mem ∧
      StartSlots sp (q 1) H.b D L t o.mem := by
  have sub : sp = H.sp - BitVec.ofNat 64 408 := by rw [at_]; bv_omega
  have top' : q 2 = sp + 408#64 := run.top.trans at_
  have bound := Stack.bound_below run.now.stack (n := 280) (e := 18446744073709551336) rfl
    (by omega)
  rw [at_] at bound
  have guard := run.now.world.guard
  have guard_in := run.now.world.guard_in
  have thread := run.thread
  have frame := Stack.owned run.now.stack (n := 408) (by omega) (by decide)
  rw [← sub] at frame
  obtain ⟨shown₃, input₃, place₃, place₄, -, -⟩ := id run.site
  have run := run.enter (d := d) (a := [(sp + 416#64, 24)]) (q' := Btcd.RiscV.put q 2 sp) sub
    split (by decide) use (List.pairwise_singleton _ _) leave far rfl thread
  simp only [BitVec.add_assoc, addLiterals] at bound
  have shownD := lists.shown _ (.head _)
  have shownL := lists.shown _ (.tail _ (.head _))
  have awayD := run.clear _ (kept _ (.head _))
  have awayL := run.clear _ (kept _ (.tail _ (.head _)))
  have some : vs ≠ [] := fun nil => by rw [nil] at first; cases first
  have full := (lists.one.start some few).2
  have base := run.index.view.chain
  have nonempty := run.index.some
  hold_facts
  clear top
  go_run
  rw [ite_eq_left bound]
  go_run
  rw [ite_eq_right full]
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).tip lib coins views ?_ ?_ deep ?_ ?_
    with [q₁, heap] place
  have now₁ := lists.same fun r mem => run.quiet r (kept r mem)
  obtain ⟨x₀, mem₀, link₀, elem₀⟩ := now₁.one.head first
  have full₁ := (now₁.one.start some few).2
  have shown₀ := lists.shown _ (.tail _ (.tail _ (List.mem_append_left _ (mem_elements mem₀))))
  have away₀ := run.clear _ (kept _ (.tail _ (.tail _ (List.mem_append_left _
    (mem_elements mem₀)))))
  obtain ⟨-, type₀, value₀⟩ := elem₀
  obtain ⟨hd, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  have node₀ := tip.1.shown
  have node₁ := base.1.shown
  have own₁ := base.1.own
  go_run
  rw [ite_eq_right full₁]
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).equalText lib coins blocks ?_ deep tip.1.hash
    base.1.hash ?_ ?_ with [q₂, heap] equal
  rw [ite_eq_left trivial] at equal
  go_run
  refine .done ⟨rfl, rfl, run.scratch lib coins ?_ ?_ ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals hold_side

set_option maxRecDepth 65536 in
/-- Both branches start behind the same block. -/
theorem leads_verifyFork (blocks : BlockLibrary G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (parts : Linked G.p VerifyPart.image m) (deep : G.deep + 512 ≤ depth)
    (run : HoldRun G V C S H [(H.sp, 408), (H.sp + 416#64, 24)] n s t l W c depth e q m)
    (slots : StartSlots H.sp back H.b D L t m)
    (frame : Owned G.p.readable G.p.writable 8 (H.sp, 408))
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 416#64, 24))
    (lists : SwitchLists G H.base D L ds ls vs ws)
    (kept : ∀ r ∈ listRanges D L ds ls, r ∈ H.kept) (few : vs.length < 2 ^ 64)
    (few' : ws.length < 2 ^ 64) (head : q 5 = D)
    (last : vs.getLast? = some v₁) (low : ChainAt G S v₁ (h₁ :: y :: r))
    (up : ws.head? = some w₀) (high : ChainAt G S w₀ (h₂ :: y :: r)) :
    Leads G.p G.lib ⟨0x2dddba#64, q, m⟩ fun o => o.pc = 0x2dde8e#64 ∧ o.regs 5 = D ∧
      HoldRun G V C S H [(H.sp, 408), (H.sp + 416#64, 24)] n s t l W c depth e o.regs o.mem ∧
      StartSlots H.sp back H.b D L t o.mem := by
  obtain ⟨back, chain, down, up', place⟩ := slots
  have shownD := lists.shown _ (.head _)
  have shownL := lists.shown _ (.tail _ (.head _))
  have awayD := run.clear _ (kept _ (.head _))
  have awayL := run.clear _ (kept _ (.tail _ (.head _)))
  have some : vs ≠ [] := fun nil => by rw [nil] at last; cases last
  have some' : ws ≠ [] := fun nil => by rw [nil] at up; cases up
  have now₁ := lists.same fun r mem => run.quiet r (kept r mem)
  have full := (now₁.one.start some few).2
  have full' := (now₁.two.start some' few').2
  obtain ⟨x₀, mem₀, link₀, elem₀⟩ := now₁.two.head up
  obtain ⟨x₁, mem₁, link₁, elem₁⟩ := now₁.one.final last
  have shown₀ := lists.shown _ (.tail _ (.tail _ (List.mem_append_right _ (mem_elements mem₀))))
  have shown₁ := lists.shown _ (.tail _ (.tail _ (List.mem_append_left _ (mem_elements mem₁))))
  have away₀ := run.clear _ (kept _ (.tail _ (.tail _ (List.mem_append_right _
    (mem_elements mem₀)))))
  have away₁ := run.clear _ (kept _ (.tail _ (.tail _ (List.mem_append_left _
    (mem_elements mem₁)))))
  obtain ⟨-, type₀, value₀⟩ := elem₀
  obtain ⟨-, type₁, value₁⟩ := elem₁
  have node₀ := high.1.shown
  have own₀ := high.1.own
  have node₁ := low.1.shown
  have own₁ := low.1.own
  have node₂ := high.2.1.1.shown
  have own₂ := high.2.1.1.own
  have node₃ := low.2.1.1.shown
  have own₃ := low.2.1.1.own
  hold_facts
  go_run
  rw [ite_eq_right full']
  go_run
  rw [ite_eq_right full]
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).equalText lib coins blocks ?_ deep high.2.1.1.hash
    low.2.1.1.hash ?_ ?_ with [q₂, heap] equal
  rw [ite_eq_left trivial] at equal
  go_run
  refine .done ⟨rfl, rfl, run.scratch lib coins ?_ ?_ ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals hold_side

end BtcLean.Impl.ISA.RV64.Chain
