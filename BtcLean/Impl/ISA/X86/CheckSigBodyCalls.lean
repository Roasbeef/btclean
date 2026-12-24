import BtcLean.Impl.ISA.HeapScriptSnoc
import BtcLean.Impl.ISA.X86.CheckSigFrame
import BtcLean.Impl.ISA.X86.CheckSigKeyEncoding
import BtcLean.Impl.ISA.X86.CheckSigSigEncoding
import BtcLean.Impl.ISA.X86.CountTests

/-!
  # The calls in the body of x86-64 EvalChecksig

  After its script copy the helper removes the signature from a legacy
  script and applies both encoding rules. The steps between these calls
  only move arguments and test results.

  Checked claims:
  * Version zero pushes the signature into an empty object. Version one
    skips the deletion.
  * The pushed signature's block is freed if there is one.
  * Every call receives the operand, the flags and the error pointer.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs data sig key err : Word} {cap n : Nat} {flags : Script.Flags}

/-- Witness version zero uses the script code as it is. -/
theorem bodyVersion (linked : Linked p m) (kind : r 3 = 1) :
    CheckedArrives p ⟨here + 504, r, f, m, fs⟩ (fun t => t.pc = here + 648 ∧ t.fsBase = fs ∧
      t.regs = r ∧ t.mem = m) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  x86_block linked 648
  rw [kind]
  simp (config := { decide := true }) only [↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

/-- A legacy script first needs the push of the signature. -/
theorem bodyPush (linked : Linked p m) (room : Room p sp) (top : r 4 = sp) (kind : r 3 = 0)
    (vec : r 5 = sig) :
    CheckedArrives p ⟨here + 504, r, f, m, fs⟩ (fun t => ∃ heap,
      Calling sp fs r heap coreAMD64BuildSignatureScriptBase (here + 539) t ∧
      t.regs 7 = sp + 80#64 ∧ t.regs 6 = sig ∧ Changes (spots sp [(80, 32)]) m heap ∧
      readLE t.mem (sp + 108#64) 4 = word 0) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  x86_block linked 648
  rw [kind]
  simp (config := { decide := true }) only [↓reduceIte]
  x86_walk linked ex room [top, vec]
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨rfl, rfl, by rw [linkSlot_eq], ?_, ?_⟩, ?_, ?_, ?_,
    ?_⟩
  · rw [linkSlot_eq]; rfl
  · simp [calleeSaved, put_apply]
  · simp [put_apply]
  · simp [put_apply]
  · spot_changes
  · x86_norm [word]
    exact StackReads.cleared _ sp 104#64

/-- The deletion receives the script object and the pushed signature. -/
theorem bodyDelete (linked : Linked p m) (room : Room p sp) (top : r 4 = sp) :
    CheckedArrives p ⟨here + 539, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m coreAMD64FindAndDeleteBase (here + 552) t ∧
      t.regs 7 = sp + 48#64 ∧ t.regs 6 = r 0) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  x86_walk linked ex room [top]
  refine ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [linkSlot_eq], ?_, ?_⟩, ?_, ?_⟩
  · rw [linkSlot_eq]; rfl
  all_goals simp [calleeSaved, put_apply]

/-- The deletion's count matters only for a policy flag. -/
theorem bodyCount (linked : Linked p m) (mask : r 13 = Eval.Consensus.argument flags) :
    CheckedArrives p ⟨here + 563, r, f, m, fs⟩ (fun t => t.pc = here + 648 ∧ t.fsBase = fs ∧
      t.regs = r ∧ t.mem = m) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  have policy : Eval.Consensus.argument flags &&& 65536#64 = 0#64 :=
    (Eval.Consensus.masks flags).1
  x86_block linked 648
  split
  · exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩
  · x86_block linked 648
    rw [mask, show Eval.Consensus.argument flags &&& 65536 = 0#64 from policy]
    simp (config := { decide := true }) only [↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

/-- The pushed signature is freed if it has a block. -/
theorem bodyDrop (linked : Linked p m) (room : Room p sp) (top : r 4 = sp)
    (field : readLE m (sp + 108#64) 4 = word (sizeField cap n)) (inline : cap = 0 → n ≤ 28)
    (small : n < 2 ^ 31) (ptr : cap ≠ 0 → readLE m (sp + 80#64) 8 = data) :
    CheckedArrives p ⟨here + 552, r, f, m, fs⟩ (fun t =>
      if cap = 0 then t.pc = here + 563 ∧ t.fsBase = fs ∧ t.regs = r ∧ t.mem = m
      else ∃ heap, Calling sp fs r heap (HeapService.free).base (here + 846) t ∧
        t.regs 7 = data ∧ Changes (spots sp [(8, 4)]) m heap) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  by_cases none : cap = 0
  · have short := inline none
    rw [sizeField, ite_eq_left none] at field
    have low := Counts.low (n := n) (by omega)
    have value := Counts.value (n := n) (by omega)
    have direct := Counts.inline (n := n) (by omega)
    x86_steps 1 linked ex room [top, field, low, value, direct, short, Counts.low28, decide_true,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte] 563
    refine ⟨by dsimp only; decide, _, .refl, ?_⟩
    dsimp only
    rw [ite_eq_left none]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [sizeField, ite_eq_right none] at field
    have ptr := ptr none
    have low := Counts.low (n := n + 29) (by omega)
    have value := Counts.value (n := n + 29) (by omega)
    have direct := Counts.inline (n := n + 29) (by omega)
    x86_walk linked ex room [top, field, ptr, low, value, direct, Counts.biased, Counts.low28,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte] 563
    refine ⟨by dsimp only; decide, _, .refl, ?_⟩
    dsimp only
    rw [ite_eq_right none]
    refine ⟨_, ⟨rfl, rfl, by rw [linkSlot_eq], ?_, ?_⟩, ?_, by spot_changes⟩
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply]
    · simp [put_apply]

/-- The count is loaded again after the release. -/
theorem bodyReload (linked : Linked p m) (room : Room p sp) (top : r 4 = sp) :
    CheckedArrives p ⟨here + 846, r, f, m, fs⟩ (fun t => t.pc = here + 563 ∧ t.fsBase = fs ∧
      (∀ j ∈ 4 :: calleeSaved, t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  x86_steps 1 linked ex room [top] 563
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, by simp [calleeSaved, put_apply], rfl⟩

/-- The signature rule receives its operand and the error pointer. -/
theorem bodySignature (linked : Linked p m) (room : Room p sp) (top : r 4 = sp)
    (mask : r 13 = Eval.Consensus.argument flags) (vec : r 5 = sig) (status : r 14 = err) :
    CheckedArrives p ⟨here + 648, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m sigRule (here + 662) t ∧ t.regs 7 = sig ∧
      t.regs 6 = Eval.Consensus.argument flags ∧ t.regs 2 = err) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  x86_walk linked ex room [top, mask, Eval.Consensus.move flags]
  refine ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [linkSlot_eq], ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [linkSlot_eq]; rfl
  all_goals simp [calleeSaved, put_apply, *]

/-- The first rule passed, so the second one is asked. -/
theorem bodyKey (linked : Linked p m) (room : Room p sp) (top : r 4 = sp)
    (mask : r 13 = Eval.Consensus.argument flags) (pass : r 0 = 1) :
    CheckedArrives p ⟨here + 662, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m keyRule (here + 685) t ∧ t.regs 6 = Eval.Consensus.argument flags) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  x86_block linked
  rw [pass]
  simp (config := { decide := true }) only [↓reduceIte]
  x86_walk linked ex room [top, mask, Eval.Consensus.move flags]
  refine ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [linkSlot_eq], ?_, ?_⟩, ?_⟩
  · rw [linkSlot_eq]; rfl
  all_goals simp [calleeSaved, put_apply, *]

/-- The first rule failed, so the helper returns zero. -/
theorem bodyRefuse (linked : Linked p m) (fail : r 0 = 0) :
    CheckedArrives p ⟨here + 662, r, f, m, fs⟩ (fun t => t.pc = here + 594 ∧ t.fsBase = fs ∧
      (∀ j ∈ 4 :: calleeSaved, t.regs j = r j) ∧ t.regs 0 = 0 ∧ t.mem = m) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  x86_block linked
  rw [fail]
  simp (config := { decide := true }) only [↓reduceIte]
  x86_block linked 594
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, by simp [calleeSaved, put_apply], rfl, rfl⟩

/-- The second rule passed, so the checker is asked next. -/
theorem bodyPass (linked : Linked p m) (room : Room p sp) (top : r 4 = sp) (pass : r 0 = 1) :
    CheckedArrives p ⟨here + 685, r, f, m, fs⟩ (fun t => t.pc = here + 693 ∧ t.fsBase = fs ∧
      t.regs = r ∧ t.mem = storeLE 1 m (sp + 8#64) 1) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  x86_steps 1 linked ex room [top, pass]
  x86_block linked 693
  rw [pass]
  simp (config := { decide := true }) only [↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.CheckSig
