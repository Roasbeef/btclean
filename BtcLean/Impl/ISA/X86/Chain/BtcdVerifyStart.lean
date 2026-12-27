import BtcLean.Impl.ISA.BlockImages.BtcdViewAMD64
import BtcLean.Impl.ISA.X86.Chain.Go.SwitchLists
import BtcLean.Impl.ISA.X86.Chain.HoldCalls
import BtcLean.Impl.ISA.X86.Chain.HoldFrame
import BtcLean.Impl.ISA.X86.Chain.HoldTactic
import BtcLean.Impl.ISA.X86.Chain.StartSlots
import BtcLean.Impl.ISA.X86.Chain.VerifyParts

/-!
  # btcd's verifyReorganizationValidity compares the ends of the two lists on x86-64

  Checked claims:
  * `leads_verifyTip`: the first block to detach is the tip of the best chain, so the function
    goes on.
  * `leads_verifyFork`: both branches start behind the same block, so the function goes on.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (ChainAt CoinState CoinView Given IndexView elements listRanges
  mem_elements)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n b : List (Word × Nat)} {s : BestStore} {t back base sp D L v₀ v₁ w₀ fs : Word}
  {l r : List BlockHeader} {h₁ h₂ y : BlockHeader} {ds ls vs ws : List Word}
  {W : Word → Word} {c : CoinState} {depth d e : Nat} {q : Nat → Word} {o : Flags} {m : Memory}

set_option maxRecDepth 65536 in
/-- The first block to detach is the tip of the best chain. -/
theorem leads_verifyTip (blocks : BlockLibrary G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (views : Linked G.p BtcdViewAMD64.image m)
    (parts : Linked G.p VerifyPart.image m)
    (run : HoldCall G V C S H f n s t l W c depth e q m) (at_ : H.sp = sp + 408#64)
    (split : d + 408 ≤ depth) (deep : G.deep + 512 ≤ d) (use : Covered [(sp + 408#64, 48)] f)
    (leave : Covered b f) (far : ∀ r ∈ b, Away r [(sp + 408#64, 48)])
    (spill : Owned (reads G.p) (writes G.p) 8 (sp + 408#64, 48))
    (link : readLE m (sp + 408#64) 8 = back) (saved : q 5 = base) (a₀ : q 0 = H.b) (a₁ : q 3 = D)
        (a₂ : q 1 = L)
    (lists : SwitchLists G m D L ds ls vs ws)
    (kept : ∀ r ∈ listRanges D L ds ls, r ∈ b ++ H.kept) (few : vs.length < 2 ^ 64)
    (first : vs.head? = some v₀) (tip : ChainAt G.base S v₀ l) :
    Leads G.p G.lib ⟨0x7a63c0#64, q, o, m, fs⟩ fun x => x.pc = 0x7a6548#64 ∧ x.fsBase = fs ∧
      x.regs 1 = D ∧
      HoldRun G V C S (H.inner sp b m) [(sp, 408), (sp + 408#64, 48)] n s t l W c d e x.regs
        x.mem ∧
      StartSlots sp back base H.b D L t x.mem := by
  have sub : sp = H.sp - BitVec.ofNat 64 408 := by rw [at_]; bv_omega
  have top' : q 4 = sp + 408#64 := run.regs.top.trans at_
  have bound : (readLE S.start (G.thread + 16#64) 8).toNat < _ := run.now.stack.bound_below (n :=
      272) (e := 18446744073709551344) rfl
    (by omega)
  rw [at_] at bound
  have guard : Shown (reads G.p) 8 (G.thread + 16#64, 8) := run.now.world.guard
  have guard_in : Within S.I (G.thread + 16#64, 8) := run.now.world.guard_in
  obtain ⟨-, thread, low_zero, high_zero, forward⟩ := id run.regs
  have frame : Owned (reads G.p) (writes G.p) _ _ :=
    run.now.stack.owned (n := 408) (by omega) (by decide)
  rw [← sub] at frame
  obtain ⟨(shown₃ : Shown (reads G.p) _ _), input₃, place₃, place₄, -, -⟩ := id run.site
  have run := run.enter (d := d) (a := [(sp + 408#64, 48)]) (q' := X86.put q 4 (sp + 8#64))
    sub split (by decide) (by decide) use (List.pairwise_singleton _ _) leave far (by hold_regs)
  simp only [BitVec.add_assoc, addLiterals] at bound
  have shownD := lists.shown _ (.head _)
  have shownL := lists.shown _ (.tail _ (.head _))
  have awayD := run.clear _ (kept _ (.head _))
  have awayL := run.clear _ (kept _ (.tail _ (.head _)))
  have some : vs ≠ [] := fun nil => by rw [nil] at first; cases first
  have full := (lists.one.start some few).2
  have best := run.index.view.chain
  have nonempty := run.index.some
  have still := run.now.world.still
  have skirts := run.now.skirts
  have apart := run.apart
  xgo_run
  rw [ite_eq_right (Nat.not_le.mpr bound)]
  xgo_run
  rw [ite_eq_right full]
  xgo_run
  x_hold_call (run.enter lib coins ?_ ?_ ?_).tip lib coins views ?_ ?_ deep ?_
    with [q₁, g₁, heap] place
  have now₁ := lists.same fun r mem => run.quiet r (kept r mem)
  obtain ⟨x₀, mem₀, link₀, elem₀⟩ := now₁.one.head first
  have full₁ := (now₁.one.start some few).2
  have shown₀ := lists.shown _ (.tail _ (.tail _ (List.mem_append_left _ (mem_elements mem₀))))
  have away₀ := run.clear _ (kept _ (.tail _ (.tail _ (List.mem_append_left _
    (mem_elements mem₀)))))
  obtain ⟨-, type₀, value₀⟩ := elem₀
  obtain ⟨hd, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  have node₀ : Shown (reads G.p) _ _ := tip.1.shown
  have node₁ : Shown (reads G.p) _ _ := best.1.shown
  have own₁ := best.1.own
  xgo_run
  rw [ite_eq_right full₁]
  xgo_run
  x_hold_call (run.enter lib coins ?_ ?_ ?_).equalText lib coins blocks ?_ deep tip.1.hash
    best.1.hash ?_ with [q₂, g₂, heap] equal
  rw [ite_eq_left trivial] at equal
  xgo_run
  rw [ite_eq_right (by rw [equal]; decide)]
  xgo_run
  refine .done ⟨rfl, rfl, rfl, run.stores lib coins ?_ ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals x_hold_side

set_option maxRecDepth 65536 in
/-- Both branches start behind the same block. -/
theorem leads_verifyFork (blocks : BlockLibrary G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (parts : Linked G.p VerifyPart.image m)
    (deep : G.deep + 512 ≤ depth)
    (run : HoldRun G V C S H [(H.sp, 408), (H.sp + 408#64, 48)] n s t l W c depth e q m)
    (slots : StartSlots H.sp back base H.b D L t m)
    (frame : Owned (reads G.p) (writes G.p) 8 (H.sp, 408))
    (spill : Owned (reads G.p) (writes G.p) 8 (H.sp + 408#64, 48))
    (lists : SwitchLists G H.base D L ds ls vs ws)
    (kept : ∀ r ∈ listRanges D L ds ls, r ∈ H.kept) (few : vs.length < 2 ^ 64)
    (few' : ws.length < 2 ^ 64) (head : q 1 = D)
    (last : vs.getLast? = some v₁) (low : ChainAt G.base S v₁ (h₁ :: y :: r))
    (up : ws.head? = some w₀) (high : ChainAt G.base S w₀ (h₂ :: y :: r)) :
    Leads G.p G.lib ⟨0x7a6548#64, q, o, m, fs⟩ fun x => x.pc = 0x7a6683#64 ∧ x.fsBase = fs ∧
      x.regs 1 = D ∧
      HoldRun G V C S H [(H.sp, 408), (H.sp + 408#64, 48)] n s t l W c depth e x.regs x.mem ∧
      StartSlots H.sp back base H.b D L t x.mem := by
  obtain ⟨back, base, chain, down, up', place⟩ := slots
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
  have node₀ : Shown (reads G.p) _ _ := high.1.shown
  have own₀ := high.1.own
  have node₁ : Shown (reads G.p) _ _ := low.1.shown
  have own₁ := low.1.own
  have node₂ : Shown (reads G.p) _ _ := high.2.1.1.shown
  have own₂ := high.2.1.1.own
  have node₃ : Shown (reads G.p) _ _ := low.2.1.1.shown
  have own₃ := low.2.1.1.own
  x_hold_facts
  xgo_run
  rw [ite_eq_right full']
  xgo_run
  rw [ite_eq_right full]
  xgo_run
  x_hold_call (run.enter lib coins ?_ ?_ ?_).equalText lib coins blocks ?_ deep high.2.1.1.hash
    low.2.1.1.hash ?_ with [q₂, g₂, heap] equal
  rw [ite_eq_left trivial] at equal
  xgo_run
  rw [ite_eq_right (by rw [equal]; decide)]
  xgo_run
  refine .done ⟨rfl, rfl, rfl, run.stores lib coins ?_ ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals x_hold_side

end BtcLean.Impl.ISA.X86.Chain
