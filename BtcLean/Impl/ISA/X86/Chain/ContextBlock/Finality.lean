import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Frame
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Waiting
import BtcLean.Impl.ISA.X86.Chain.IsFinalTx

/-!
  # The loop over the lock times in ContextualCheckBlock of Core on x86-64

  Checked claims:
  * `finality`: the function goes on exactly if every transaction is final.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Final Later taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs a : Word} {m heap : Memory}
  {r u : Nat → Word} {g : Flags} {n t c : Nat} {tx : Tx} {xs : List Tx} {post : State → Prop}

/-- The registers of a stage. -/
local macro "registers" : tactic => `(tactic| (constructor <;> x_fact))

set_option maxRecDepth 65536 in
/-- The loop. -/
theorem finality (host : Host p lib fs)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552)
    (stateGap : Apart (r 4 - 17544#64, 17552) (r 6, 72)) (low : n < 2 ^ 31) (early : t < 2 ^ 32)
    (stage : Stage p H fs (.ofNat 64 n) c r m u heap) (waiting : Waiting p t a (tx :: xs) u heap)
    (good : (∀ x ∈ tx :: xs, Final x.body n t) → ∀ u g heap,
      Stage p H fs (.ofNat 64 n) c r m u heap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 440#64, u, g, heap, fs⟩ post)
    (bad : ¬(∀ x ∈ tx :: xs, Final x.body n t) → ∀ u g heap,
      Stage p H fs (.ofNat 64 n) c r m u heap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 287#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 269#64, u, g, heap, fs⟩ post := by
  induction xs generalizing a tx u g heap with | nil => ?_ | cons y xs ih => ?_
  all_goals
    obtain ⟨u13, u15, u14, room, ⟨⟨shown, fixed⟩, d, ptr, object⟩, rows⟩ := waiting
    change Shown (reads p) 8 _ at shown
    change Fixed (writes p) _ at fixed
    have ⟨u3, u4, u5, u12, df⟩ := stage.regs
    have code := stage.saved.code
    have ⟨guard, guardFixed, keep, _, _⟩ := host
    have code' := code .contextualCheckBlock
    have old : Later (user p) heap heap := .refl
    x_run code'
    x_call (leads_isFinalTx (height := n) (time := t) (tx := tx) host code)
      (r6 := by
        x_fact
        rw [narrow_ofNat, BitVec.setWidth_setWidth_of_le _ (by decide),
          BitVec.setWidth_eq]) with q out changes told
    have now : Stage p H fs (.ofNat 64 n) c r m q out :=
      stage.moved host stackTaken stateGap (d := 0) (S := [(r 4 - 17544#64, 16744)])
        (.changes (by region) (by
          simpa using taken_part (stage.step.owned stackTaken) (by region)))
        (by simpa using .inl (by region)) old (by registers)
    clear stage
  · rcases told with ⟨yes, q0⟩ | ⟨no, q0⟩
    · x_run code' 256 287
      x_run code' 269 440
      refine leads_branch (fun _ => ?_) fun no => absurd rfl no
      refine good (by simpa using yes) _ _ out
        { now with regs := now.regs.keep (l := [3, 4, 5, 12, 48]) ?_ (by decide) }
      x_keeps
    · x_run code' 256 287
      exact bad (fun all => no (all tx (by simp))) _ _ out now
  · rcases told with ⟨yes, q0⟩ | ⟨no, q0⟩
    · x_run code' 256 287
      x_run code' 269 440
      refine leads_branch (fun yes => absurd yes ?_) fun _ => ?_
      · simp only [List.length_cons] at room ⊢
        clear * - room
        bv_omega
      refine ih (a := a + 16#64) (tx := y)
        { now with regs := now.regs.keep (l := [3, 4, 5, 12, 48]) ?_ (by decide) }
        ⟨?_, ?_, ?_, ?_, rows⟩ (fun all => good (by simpa using ⟨yes, by simpa using all⟩))
        fun some => bad fun all => some fun x mem => all x (.tail _ mem)
      · x_keeps
      · x_fact
      · x_fact
      · x_fact
        simp only [List.length_cons]
        clear * - room
        bv_omega
      · simp only [List.length_cons] at room ⊢
        clear * - room
        bv_omega
    · x_run code' 256 287
      exact bad (fun all => no (all tx (by simp))) _ _ out now

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
