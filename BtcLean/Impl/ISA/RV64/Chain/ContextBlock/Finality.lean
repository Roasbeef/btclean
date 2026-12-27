import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Frame
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Waiting
import BtcLean.Impl.ISA.RV64.Chain.IsFinalTx

/-!
  # The loop over the lock times in ContextualCheckBlock of Core on RV64

  Checked claims:
  * `finality`: the function goes on exactly if every transaction is final.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell a : Word} {n t c : Nat} {tx : Tx} {xs : List Tx} {post : State → Prop}

/-- The registers of a stage. -/
local macro "registers" : tactic => `(tactic|
  (constructor
   case kept => rv_keeps
   all_goals rv_fact))

set_option maxRecDepth 65536 in
/-- The loop. -/
theorem finality (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488)
    (stateGap : Apart (r 2 - 17488#64, 17488) (r 11, 72)) (low : n < 2 ^ 31) (early : t < 2 ^ 32)
    (stage : Stage p lib H cell (.ofNat 64 n) c r m u heap)
    (waiting : Waiting p t a (tx :: xs) u heap)
    (good : (∀ x ∈ tx :: xs, Final x.body n t) → ∀ u heap,
      Stage p lib H cell (.ofNat 64 n) c r m u heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 406#64, u, heap⟩ post)
    (bad : ¬(∀ x ∈ tx :: xs, Final x.body n t) → ∀ u heap,
      Stage p lib H cell (.ofNat 64 n) c r m u heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 230#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 216#64, u, heap⟩ post := by
  induction xs generalizing a tx u heap with | nil => ?_ | cons y xs ih => ?_
  all_goals
    obtain ⟨u22, u23, u24, room, ⟨⟨shown, fixed⟩, d, ptr, object⟩, rows⟩ := waiting
    have saved := stage.saved
    have ⟨u2, u8, u9, u18, u19, u20, u21, kept⟩ := stage.regs
    have host := saved.host
    have code := saved.code
    have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
    have keep := host.keep
    have code' := code .contextualCheckBlock
    have old : Later p heap heap := .refl
    rv_run code'
    rv_call leads_isFinalTx (height := n) (time := t) (tx := tx) host code with q out changes told
    have now : Stage p lib H cell (.ofNat 64 n) c r m q out :=
      stage.moved stackTaken stateGap (d := 0) (.changes changes (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
        exact taken_part (stage.step.owned stackTaken) (by region)))
        (by simpa using by region) old host code (by registers)
    clear saved stage kept
  · rcases told with ⟨yes, q10⟩ | ⟨no, q10⟩
    · rv_run code' 210
      rv_run code' 406 216
      refine leads_branch (fun _ => ?_) fun no => absurd rfl no
      refine good (by simpa using yes) _ out
        { now with regs := now.regs.keep (l := [2, 8, 9, 18, 19, 20, 21, 3, 4]) ?_ (by decide) }
      rv_keeps
    · rv_run code' 230
      exact bad (fun all => no (all tx (by simp))) q out now
  · rcases told with ⟨yes, q10⟩ | ⟨no, q10⟩
    · rv_run code' 210
      rv_run code' 406 216
      refine leads_branch (fun yes => absurd yes ?_) fun _ => ?_
      · simp only [List.length_cons] at room ⊢
        clear * - room
        bv_omega
      refine ih (a := a + 16#64) (tx := y)
        { now with regs := now.regs.keep (l := [2, 8, 9, 18, 19, 20, 21, 3, 4]) ?_ (by decide) }
        ⟨?_, ?_, ?_, ?_, rows⟩ (fun all => good (by simpa using ⟨yes, by simpa using all⟩))
        fun some => bad fun all => some fun x mem => all x (.tail _ mem)
      · rv_keeps
      · rv_fact
      · rv_fact
      · rv_fact
        simp only [List.length_cons]
        clear * - room
        bv_omega
      · simp only [List.length_cons] at room ⊢
        clear * - room
        bv_omega
    · rv_run code' 230
      exact bad (fun all => no (all tx (by simp))) q out now

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
