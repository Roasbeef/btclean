import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Expected
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Frame
import BtcLean.Impl.ISA.RV64.Chain.ScriptCopy

/-!
  # The copy of the expected script in ContextualCheckBlock of Core on RV64

  Checked claims:
  * `copyExpected`: the function copies the script with the height for the comparison.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap mid : Memory}
  {r u v : Nat → Word} {cell n : Word} {script : List UInt8} {c d : Nat} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The copy of the script. -/
theorem copyExpected (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488)
    (stateGap : Apart (r 2 - 17488#64, 17488) (r 11, 72))
    (stage : Stage p lib H cell n c r m v heap)
    (now : Expected p lib H cell r v heap d script u mid) (some : 0 < script.length)
    (next : ∀ u fin, Stage p lib H cell (r 2 - 664#64) (c + d) r m u fin →
      TempScript p H (r 2 - 664#64) script (r 2 - 664#64) fin → u 24 = r 2 - 504#64 →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 496#64, u, fin⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 472#64, u, mid⟩ post := by
  obtain ⟨host, code, text, few, since, same, u2, u24, kept⟩ := now
  have ⟨v2, v8, v9, v18, v19, v20, v21, kept'⟩ := stage.regs
  have u9 := (kept 9 (by simp)).trans v9
  have u18 := (kept 18 (by simp)).trans v18
  have u19 := (kept 19 (by simp)).trans v19
  have u20 := (kept 20 (by simp)).trans v20
  have u21 := (kept 21 (by simp)).trans v21
  have u3 := (kept 3 (by simp)).trans (kept' 3 (by simp))
  have u4 := (kept 4 (by simp)).trans (kept' 4 (by simp))
  have code' := code .contextualCheckBlock
  have start := stage.moved stackTaken stateGap since (by simpa using .refl) same host code
    (⟨v2, v8, v9, v18, v19, v20, v21, kept'⟩ : Regs cell n r v)
  clear stage since same
  have still := host.keep
  have old : Later p mid mid := .refl
  have size := text.size
  rw [ite_eq_left few] at size
  have place : r 2 - 504#64 = r 2 + 18446744073709551112#64 := BitVec.sub_eq_add_neg ..
  rw [place] at text
  rv_run code' 486
  rv_call (leads_scriptCopy (bytes := script) (cell := cell) (H := H)) with q fin changes text'
  rv_run code' 496
  rw [sext_word (by omega), toNat_small (by omega)]
  refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
  have front : r 2 - 664#64 = r 2 + 18446744073709550952#64 := BitVec.sub_eq_add_neg ..
  have moved : Since H [] [(r 2 - 664#64, 32), (r 2 - 880#64, 80)] 0 mid fin := by
    refine .changes ?_ ?_
    · region
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨taken_part (start.step.owned stackTaken) (by region),
        taken_part (start.step.owned stackTaken) (by region)⟩
  refine next _ fin (start.moved (d := 0) stackTaken stateGap moved ?_ old host code ?_) ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by region, by region⟩
  · constructor
    case kept => rv_keeps
    all_goals rv_fact
  · rw [front]
    exact text'
  · rv_fact

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
