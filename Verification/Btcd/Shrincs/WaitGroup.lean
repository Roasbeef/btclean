import Perennial.Proof.sync.Results

/-!
  # Starting a goroutine with WaitGroup.Go

  The caller adds the worker's result to the join condition. The forked
  goroutine runs the supplied closure and passes its postcondition to Done
  on the normal return path through the deferred function.

  Checked claims:
  * `wpWaitGroupGo` transfers one worker's result to Wait.
-/

namespace Perennial.ShrincsGo
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open sync.join

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [sync.Assumptions]

/-- WaitGroup.Go increments the count before launching the goroutine and
joins the worker's postcondition with the outstanding work. -/
theorem wpWaitGroupGo (wg : Loc) (n : w32) (P Q : IProp GF) (f : GoFunc)
    (h : sint.Z n < 2 ^ 31 - 1) :
    {{ (isPkgInit (PROP := IProp GF) pkg_id.sync ∗ ownAdder wg n P ∗
        WP (App (Val #f) (Val #())) {{ fun v => iprop(⌜v = #()⌝ ∗ Q) }} : IProp GF) }}
      (App (Val (wg @!! go.GoType.PointerType sync.WaitGroup.ty @!! go!"Go")) (Val #f))
    {{ RET #(); ownAdder wg (n + W32 1) iprop(P ∗ Q) }} := by
  iintro %Φ ⟨#Hsync, Hadds, Hf⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply sync.join.WaitGroup.wp_Add Q wg P n $$ [Hadds] as ⟨Hadds, Hdone⟩
  · iframe; ipureintro; exact h
  wp_bind (Fork _)
  iapply wp_fork $$ [wg f Hf Hdone]
  · inext
    wp_auto
    wp_apply wp_with_defer_recover as %d %pnc Hd Hpnc
    wp_bind (App (Val #f) (Val #()))
    iapply wp_wand $$ Hf
    iintro %v ⟨%hv, HQ⟩
    subst v
    wp_auto
    wp_apply wp_recoverPanic $$ [$Hpnc] as Hpnc
    wp_apply sync.join.WaitGroup.wp_Done Q wg $$ [Hdone HQ]
    · iframe
    itrivial
  inext
  wp_auto
  iapply HΦ
  iframe

end Perennial.ShrincsGo
