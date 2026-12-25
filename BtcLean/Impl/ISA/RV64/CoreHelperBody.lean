import BtcLean.Impl.ISA.HeapScriptSnoc
import BtcLean.Impl.ISA.RV64.CoreCounts
import BtcLean.Impl.ISA.RV64.CoreDeleteLive
import BtcLean.Impl.ISA.RV64.CoreHelperFrame
import BtcLean.Impl.ISA.RV64.CoreKeyEncoding
import BtcLean.Impl.ISA.RV64.CoreLinked
import BtcLean.Impl.ISA.RV64.CorePushEnter
import BtcLean.Impl.ISA.RV64.CoreSigEncoding
import BtcLean.Impl.ISA.RV64.CoreWalk
import BtcLean.Impl.ISA.X86.CountTests

/-!
  # The calls in the body of RV64 EvalChecksig

  After its script copy the helper removes the signature from a legacy
  script and applies both encoding rules. The steps between these calls
  only move arguments and test results.

  Checked claims:
  * Version zero pushes the signature into an empty object. Version one
    skips the deletion.
  * The pushed signature's block is freed if there is one.
  * Every call receives the operand, the flags and the error pointer.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {E : HelperCall} {data : Word}
  {cap n : Nat}

/-- Witness version zero uses the script code as it is. -/
theorem bodyVersion (linked : Linked p m) (hold : HelperHold E r) (kind : E.version ≠ .base) :
    CheckedArrives p ⟨helperEntry + 366, r, m⟩ (fun t => t.pc = helperEntry + 484 ∧
      t.regs = r ∧ t.mem = m) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  have r8 : r 8 = 1#64 := by
    rw [hold.all.2.2.2.1, versionWord, ite_eq_right kind]
    rfl
  rv_block linked 484
  rv_norm [r8]
  exact ⟨_, .refl, rfl, rfl, rfl⟩

/-- A legacy script first needs the push of the signature. -/
theorem bodyPush (linked : Linked p m) (room : Room p 65536 240 0 E.sp) (hold : HelperHold E r)
    (kind : E.version = .base) :
    CheckedArrives p ⟨helperEntry + 366, r, m⟩ (fun t =>
      Calling E.sp r t.mem push (helperEntry + 388) t ∧ t.regs 10 = E.sp + 88#64 ∧
      t.regs 11 = E.sig ∧ Changes (spots E.sp [(88, 32)]) m t.mem ∧
      readLE t.mem (E.sp + 116#64) 4 = word 0) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨top, -, -, r8, -, r18, -⟩ := hold.all
  rw [versionWord, ite_eq_left kind] at r8
  rv_steps 6 linked ex room [top, r8, r18]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, top, by simp [saved, put_apply]⟩, rfl, rfl,
    by rv_spots, X86.StackReads.cleared _ E.sp 112#64⟩

/-- The deletion receives the script object and the pushed signature. -/
theorem bodyDelete (linked : Linked p m) (hold : HelperHold E r) :
    CheckedArrives p ⟨helperEntry + 388, r, m⟩ (fun t =>
      Calling E.sp r m delete (helperEntry + 396) t ∧ t.regs 10 = E.sp + 56#64 ∧
      t.regs 11 = r 10) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  have top := hold.all.1
  rv_block linked
  rv_norm [top]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, top, by simp [saved, put_apply]⟩, rfl, rfl⟩

/-- Core's policy bits are clear in a consensus flag word. -/
private theorem policy (flags : Script.Flags) :
    X86.Eval.Consensus.argument flags >>> 16 &&& 1#64 = 0#64 := by
  cases flags
  decide +revert +kernel

/-- The number of deletions matters only for a policy flag. -/
theorem bodyCount (linked : Linked p m) (hold : HelperHold E r) {o : Word}
    (at_ : o = 406 ∨ o = 604) :
    CheckedArrives p ⟨helperEntry + o, r, m⟩ (fun t => t.pc = helperEntry + 484 ∧
      (∀ j ∈ helperKept, t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  have none := policy E.flags
  have r9 := hold.all.2.2.2.2.1
  rcases at_ with rfl | rfl
  · rv_block linked 484
    split
    · exact ⟨_, .refl, rfl, fun _ _ => rfl, rfl⟩
    · rv_block linked 484
      rv_norm [r9, none]
      exact ⟨_, .refl, rfl, by simp [helperKept, put_apply], rfl⟩
  · rv_block linked 484
    split
    · rv_block linked 484
      rv_norm [r9, none]
      exact ⟨_, .refl, rfl, by simp [helperKept, put_apply], rfl⟩
    · rv_block linked 484
      exact ⟨_, .refl, rfl, fun _ _ => rfl, rfl⟩

/-- The pushed signature is freed if it has a block. -/
theorem bodyDrop (linked : Linked p m) (room : Room p 65536 240 0 E.sp) (hold : HelperHold E r)
    (field : readLE m (E.sp + 116#64) 4 = word (sizeField cap n)) (inline : cap = 0 → n ≤ 28)
    (small : n < 2 ^ 30) (ptr : cap ≠ 0 → readLE m (E.sp + 88#64) 8 = data) :
    CheckedArrives p ⟨helperEntry + 396, r, m⟩ (fun t => t.mem = m ∧ HelperHold E t.regs ∧
      if cap = 0 then t.pc = helperEntry + 406
      else t.pc = HeapService.free.base ∧ t.regs 1 = helperEntry + 604 ∧ t.regs 10 = data) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  have top := hold.all.1
  by_cases none : cap = 0
  · have short := inline none
    rw [sizeField, ite_eq_left none] at field
    have sign := X86.Counts.signed (n := n) (by omega)
    have value : (word n).toNat = n := X86.Counts.value (by omega)
    rv_steps 1 linked ex room [top, field, sign, value, short] 406
    simp only [show decide (28 < n) = false by simpa using short, Bool.false_eq_true, ↓reduceIte,
      none]
    exact ⟨_, .refl, rfl, hold.keep (by simp [helperKept, put_apply]), rfl⟩
  · rw [sizeField, ite_eq_right none] at field
    have sign := X86.Counts.signed (n := n + 29) (by omega)
    have value : (word (n + 29)).toNat = n + 29 := X86.Counts.value (by omega)
    have wide : decide (28 < n + 29) = true := by simp
    rv_steps 2 linked ex room [top, field, sign, value, wide, ptr none] 406
    simp only [ite_eq_right none]
    exact ⟨_, .refl, rfl, hold.keep (by simp [helperKept, put_apply]), by dsimp only; decide, rfl,
      rfl⟩

/-- The signature rule receives its operand and the error pointer. -/
theorem bodySignature (linked : Linked p m) (hold : HelperHold E r) :
    CheckedArrives p ⟨helperEntry + 484, r, m⟩ (fun t =>
      Calling E.sp r m sigRule (helperEntry + 494) t ∧ t.regs 10 = E.sig ∧
      t.regs 11 = X86.Eval.Consensus.argument E.flags ∧ t.regs 12 = E.err) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨top, -, -, -, r9, r18, -, -, r21, -⟩ := hold.all
  rv_block linked
  rv_norm [top, r9, r18, r21]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, top, by simp [saved, put_apply]⟩, rfl, rfl,
    rfl⟩

/-- The first rule passed, so the second one is asked. -/
theorem bodyKey (linked : Linked p m) (hold : HelperHold E r) (pass : r 10 = 1) :
    CheckedArrives p ⟨helperEntry + 494, r, m⟩ (fun t =>
      Calling E.sp r m keyRule (helperEntry + 508) t ∧
      t.regs 11 = X86.Eval.Consensus.argument E.flags) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨top, -, -, -, r9, r18, -, -, r21, -⟩ := hold.all
  rv_block linked
  rv_norm [pass, show (1#64 == 0#64) = false from rfl]
  rv_block linked
  rv_norm [top, r9, pass]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, top, by simp [saved, put_apply]⟩, rfl⟩

/-- The first rule failed, so the helper returns zero. -/
theorem bodyRefuse (linked : Linked p m) (fail : r 10 = 0) :
    CheckedArrives p ⟨helperEntry + 494, r, m⟩ (fun t => t.pc = helperEntry + 432 ∧
      (∀ j ∈ helperKept, j ≠ 8 → t.regs j = r j) ∧ t.regs 8 = 0 ∧
      t.mem = m) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  rv_block linked
  rv_norm [fail, show (0#64 == 0#64) = true from rfl]
  rv_block linked 432
  exact ⟨_, .refl, rfl, by simp [helperKept, put_apply], rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
