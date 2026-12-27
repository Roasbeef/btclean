import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.HeightCopy
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Expected
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Frame
import BtcLean.Impl.ISA.X86.Chain.ScriptCopy

/-!
  # The copy of the expected script in ContextualCheckBlock of Core on x86-64

  Checked claims:
  * `Stage.built`: a step that writes only the free part of the stack keeps the frame.
  * `copyExpected`: the function copies the script that it expects.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (FreshState Later Since TempScript changes_copy taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs n n' : Word} {c d : Nat}
  {m heap mid : Memory} {r u v q : Nat → Word} {g : Flags} {S : List (Word × Nat)}
  {script : List UInt8} {post : State → Prop}

/-- The function may write the free part of its stack. -/
theorem Stage.built (stage : Stage p H fs n c r m u heap) (host : Host p lib fs)
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552)
    (stateGap : Apart (r 4 - 17544#64, 17552) (r 6, 72)) (step : Since H [] S d heap mid)
    (inside : ∀ q ∈ S, Part q (room r)) (later : Later (user p) heap mid)
    (index : readLE mid (r 4 - 800#64) 8 = r 1) (manager : readLE mid (r 4 - 792#64) 8 = r 2)
    (regs : Regs n' r q) : Stage p H fs n' (c + d) r m q mid := by
  have whole (q : Word × Nat) (mem : q ∈ S) : Part q (r 4 - 17544#64, 17544) :=
    (inside q mem).trans (by region)
  refine ⟨stage.saved.copied host later (step.copy (taken_part (stage.step.owned stackTaken)
      (show Part (r 4 - 64#64, 72) _ by region)) fun q mem => ?_), regs, index, manager,
    stage.later.trans later,
    stage.step.trans step (by simp) fun q mem => .inl ⟨_, by simp, whole q mem⟩,
    stage.fresh.since step fun q mem => stateGap.mono ((whole q mem).trans (.head (by decide)))⟩
  exact (show Apart (room r) (r 4 - 64#64, 72) by region).mono (inside q mem)

set_option maxRecDepth 65536 in
/-- The copy of the script. -/
theorem copyExpected (host : Host p lib fs)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552)
    (stateGap : Apart (r 4 - 17544#64, 17552) (r 6, 72)) (stage : Stage p H fs n c r m v heap)
    (now : Expected p H r heap d script u mid) (some : 0 < script.length)
    (next : ∀ u g fin, Stage p H fs (r 4 - 616#64) (c + d) r m u fin →
      TempScript (user p) H (r 4 - 616#64) script (r 4 - 616#64) fin → u 14 = r 4 - 440#64 →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1460#64, u, g, fin, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1427#64, u, g, mid, fs⟩ post := by
  obtain ⟨⟨code, index, manager, u4, u5, u12, df⟩, text, few, since, same, u14⟩ := now
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have taken := since.owned (stage.step.owned stackTaken)
  have code' := code .contextualCheckBlock
  have old : Later (user p) mid mid := .refl
  have size := text.size
  rw [ite_eq_left few, show r 4 - 440#64 + 28#64 = r 4 - 412#64 from by bv_omega] at size
  have place : r 4 - 440#64 = r 4 + 18446744073709551176#64 := BitVec.sub_eq_add_neg ..
  x_run code'
  refine leads_pause (known := fun fin => Linked p CoreBlockAMD64.image fin ∧
    TempScript (user p) H (r 4 - 440#64) script (r 4 - 440#64) fin ∧
    readLE fin (r 4 - 412#64) 4 = .ofNat 64 script.length ∧
    readLE fin (r 4 - 800#64) 8 = r 1 ∧ readLE fin (r 4 - 792#64) 8 = r 2 ∧
    readLE fin (r 4 - 816#64) 8 = 4319734#64 ∧ Later (user p) heap fin ∧
    Changes [(r 4 - 816#64, 8)] mid fin)
    ⟨by assumption, text.copied few (changes_copy (rs := [(r 4 - 816#64, 8)]) (by region)
      (by simpa using by region)), by x_fact, by x_fact, by x_fact, by x_fact, by assumption,
      by region⟩ ?_
  clear code code' text index manager size same old
  rintro low ⟨code, text, size, index, manager, ret, same, stores⟩
  rw [place] at text
  replace since : Since H [] [room r] d heap low := since.trans (d := 0)
    (.changes (H := H) stores (by simpa using taken_part taken (by region))) (by simp)
    (by simpa using .inl (by region))
  replace taken := since.owned (stage.step.owned stackTaken)
  clear stores
  x_call (leads_scriptCopy (bytes := script) (H := H)) with q fin changes text'
  have code' := code .contextualCheckBlock
  x_run code' 1460
  rw [narrow_ofNat, toNat_small32 (by omega)]
  refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
  have moved : Since H [] [(r 4 - 616#64, 32), (r 4 - 872#64, 64)] 0 low fin := by
    refine .changes (by region) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨taken_part taken (by region), taken_part taken (by region)⟩
  refine next _ _ fin (stage.built host stackTaken stateGap (S := [room r])
    (since.trans (d := 0) moved (by simp) ?_) (by simpa using .refl) same (by x_fact) (by x_fact)
    ⟨?_, ?_, ?_, ?_, ?_⟩) ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.inl ⟨_, rfl, by region⟩, .inl ⟨_, rfl, by region⟩⟩
  case refine_7 =>
    rw [show r 4 - 616#64 = r 4 + 18446744073709551000#64 from by bv_omega]
    exact text'
  all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
