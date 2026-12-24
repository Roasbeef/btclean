import BtcLean.Impl.ISA.RV64.VerifyScriptArguments

/-!
  # The return of the signature helper for any script code

  The helper frees a script code of more than 28 bytes, compares its guard
  and restores the caller's registers. Success and failure share this path.

  Checked claims:
  * Both buffers that can hold the script code are released.
  * The result bit, the saved registers and memory reach the caller.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access executable imageIndex)
open VerifyWitness (sp)
open Verify (child)
open Tokenizer (word)
open KeyHash (StackRoom GlobalRegs CheckSaved checkFrame codeObject codeCount codeBuffer
  respondCode)
open ScriptDelete (Steps respondDelete resultBuffer)

set_option maxRecDepth 65536

variable {q r : Nat → Word} {m : Memory} {array version buffer ptr address : Word}
  {script code signature key : List UInt8} {s : State} {n : Nat}

/-- The loaded size word exceeds 28 exactly for an external script code. -/
theorem countTest (bound : n ≤ 10000) :
    (28 : Word).toNat < (((word (codeCount n)).truncate 32).signExtend 64).toNat ↔ 28 < n := by
  have small : codeCount n ≤ 10029 := by unfold codeCount; split <;> omega
  rw [Tokenizer.extend_small (by omega), word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    show (28 : Word).toNat = 28 from rfl]
  unfold codeCount
  split <;> omega

/-- The common epilogue reads the guard and all saved registers. -/
theorem epilogue (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (top : r 2 = child sp) (even : r 1 &&& ~~~1 = r 1)
    (stack : q 2 = checkFrame) (cell : q 20 = 0x6028)
    (fixed : GlobalRegs r q) (saved : CheckSaved r m) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    Returns permissions ⟨coreRV64EvalCheckSigBase + 440, q, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = q 8 ∧ t.mem = m) := by
  have exec : Need (some permissions)
      (fun p => TextAccess p coreRV64EvalCheckSigBase
        coreRV64EvalCheckSig.size) := Need.some.mpr ex
  obtain ⟨link, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, canary⟩ := saved
  change RunToRetC (some permissions) _ _
  rv_block mapped
  rw [stack, cell, canary, guard]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [stack]
  iterate 13 refine ⟨access (by decide), ?_⟩
  rw [link, even, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]
  exact ⟨rfl, ⟨rfl, top.symm, fixed.1, fixed.2, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, trivial⟩

/-- The size test has selected the release or the epilogue. -/
def Sized (n : Nat) (value : Word) (q : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = (if 28 < n then coreRV64EvalCheckSigBase + 624 else coreRV64EvalCheckSigBase + 440) ∧
    t.regs 8 = value ∧ (∀ j, j ≠ 8 → j ≠ 14 → j ≠ 15 → t.regs j = q j) ∧ t.mem = m

/-- The checker's answer continues at the size test with its result in x8. -/
theorem sizeTest (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (stack : q 2 = checkFrame) (bound : n ≤ 10000)
    (count : readLE m (codeObject + 28) 4 = word (codeCount n)) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 432, q, m⟩ (Sized n (q 8) q m) := by
  rv_window mapped ex
  rw [stack]
  erw [count]
  refine ⟨access (by decide), ⟨_, _, _⟩, .refl, ?_, rfl, ?_, rfl⟩
  · simp only [decide_eq_true_eq]
    exact ite_congr (propext (countTest bound)) (fun _ => rfl) fun _ => rfl
  intro j _ a b
  simp [put_apply, a, b]

/-- A refused encoding clears x8 before the same test. -/
theorem refuse (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (zero : q 10 = 0) (stack : q 2 = checkFrame) (bound : n ≤ 10000)
    (count : readLE m (codeObject + 28) 4 = word (codeCount n)) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 494, q, m⟩ (Sized n 0 q m) := by
  rv_window mapped ex
  rw [zero, ite_eq_left (by decide)]
  rv_window mapped ex
  rw [stack]
  erw [count]
  refine ⟨access (by decide), ⟨_, _, _⟩, .refl, ?_, rfl, ?_, rfl⟩
  · simp only [decide_eq_true_eq]
    exact ite_congr (propext (countTest bound)) (fun _ => rfl) fun _ => rfl
  intro j a b c
  simp [put_apply, a, b, c]

/-- The release loads the script code's pointer. -/
theorem askFree (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (stack : q 2 = checkFrame) (pointer : readLE m codeObject 8 = buffer) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 624, q, m⟩ (fun t =>
      t.pc = coreRV64FreePLTBase ∧ t.regs 1 = coreRV64EvalCheckSigBase + 634 ∧
      t.regs 10 = buffer ∧ (∀ j, j ≠ 1 → j ≠ 10 → t.regs j = q j) ∧ t.mem = m) := by
  rv_window mapped ex
  rw [stack]
  erw [pointer]
  refine ⟨access (by decide), _, .refl, rfl, rfl, rfl, ?_, rfl⟩
  intro j a b
  simp [put_apply, a, b]

/-- The release returns to a jump to the epilogue. -/
theorem freed (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 634, q, m⟩
      (· = ⟨coreRV64EvalCheckSigBase + 440, q, m⟩) := by
  rv_window mapped ex
  exact ⟨_, .refl, rfl⟩

/-- The service releases either buffer at the last link. -/
theorem respondFree (pc : s.pc = 0x5600) (link : s.regs 1 = coreRV64EvalCheckSigBase + 634)
    (place : buffer = codeBuffer ∨ buffer = resultBuffer) (arg : s.regs 10 = buffer) :
    respondDelete s = some ⟨s.regs 1, s.regs, s.mem⟩ := by
  rcases place with eq | eq <;> subst eq <;>
    simp (config := { decide := true }) [respondDelete, respondCode, pc, link, arg]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The helper has returned to the instruction after its call. -/
structure Left (value : Word) (r : Nat → Word) (s t : State) : Prop where
  /-- The path ends in a decoded and checked return. -/
  path : ∃ u, Steps s u ∧ Returns permissions u (· = t)
  /-- Control is at the caller's link. -/
  pc : t.pc = r 1
  /-- The registers outside the volatile set are restored. -/
  restored : GetOp.Restored r t.regs
  /-- The result register holds the helper's status. -/
  value : t.regs 10 = value
  /-- The release changes no visible byte. -/
  mem : t.mem = s.mem

variable [room : StackRoom (BitVec 64)]

/-- After the size test every script code leads to the caller. -/
theorem ScriptMemory.leave (h : ScriptMemory version script code signature key buffer ptr address
    array r s.mem) {value : Word} {a : State} (test : CheckedTrace permissions s a)
    (sized : Sized code.length value s.regs s.mem a) (top : r 2 = child sp)
    (even : r 1 &&& ~~~1 = r 1) (stack : s.regs 2 = checkFrame) (cell : s.regs 20 = 0x6028)
    (fixed : GlobalRegs r s.regs) : ∃ t, Left value r s t := by
  have loaded := h.image.mapped h.size (imageIndex coreRV64EvalCheckSigBase) rfl
    (by decide +kernel)
  have ex := executable .checkSig (by decide +kernel)
  obtain ⟨pc₁, value₁, keep, mem⟩ := sized
  by_cases long : 28 < code.length
  · rw [ite_eq_left long] at pc₁
    obtain ⟨b, ask, pc₂, link, arg, keep₂, mem₂⟩ := askFree (test.mapped loaded ex.2) ex
      ((keep 2 (by decide) (by decide) (by decide)).trans stack) (mem.symm ▸ h.pointer long)
    rw [← pc₁] at ask
    obtain ⟨c, jump, entry, mem₃, keep₃⟩ := ((h.image.trace test).trace ask).free h.size b.regs
    rw [← pc₂] at jump
    have through : CheckedTrace permissions s c := (test.trans ask).trans jump
    have link₃ : c.regs 1 = coreRV64EvalCheckSigBase + 634 :=
      (keep₃ 1 (by decide) (by decide)).trans link
    have reply := respondFree entry link₃ h.place
      ((keep₃ 10 (by decide) (by decide)).trans arg)
    have same : c.mem = s.mem := (mem₃.trans mem₂).trans mem
    have all (j : Nat) (a₁ : j ≠ 1) (a₂ : j ≠ 10) (a₅ : j ≠ 6)
        (a₆ : j ≠ 28) : c.regs j = a.regs j := (keep₃ j a₅ a₆).trans (keep₂ j a₁ a₂)
    obtain ⟨_, back, rfl⟩ := freed (through.mapped loaded ex.2) ex (q := c.regs)
    rw [← link₃] at back
    have kept (j : Nat) (b₁ : j ≠ 1) (b₂ : j ≠ 10) (b₃ : j ≠ 6) (b₄ : j ≠ 28) (b₅ : j ≠ 8)
        (b₆ : j ≠ 14) (b₇ : j ≠ 15) : c.regs j = s.regs j :=
      (all j b₁ b₂ b₃ b₄).trans (keep j b₅ b₆ b₇)
    have ending := epilogue (through.mapped loaded ex.2) ex top even (q := c.regs)
      (by rw [kept 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), stack])
      (by rw [kept 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), cell])
      (fixed.trans ⟨kept 3 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide),
        kept 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)⟩)
      (same.symm ▸ h.saved) (same.symm ▸ h.guard)
    obtain ⟨u, t, path, ret, step, site, restored, value, final⟩ := ending
    exact ⟨t, ⟨_, (Steps.checked through).trans ((Steps.reply reply).append back),
      u, t, path, ret, step, rfl⟩, site, restored,
      (value.trans (all 8 (by decide) (by decide) (by decide) (by decide))).trans value₁,
        final.trans same⟩
  rw [ite_eq_right long] at pc₁
  have ending := epilogue (test.mapped loaded ex.2) ex top even
    (q := a.regs) ((keep 2 (by decide) (by decide) (by decide)).trans stack)
    ((keep 20 (by decide) (by decide) (by decide)).trans cell)
    (fixed.trans ⟨keep 3 (by decide) (by decide) (by decide),
      keep 4 (by decide) (by decide) (by decide)⟩)
    (mem.symm ▸ h.saved) (mem.symm ▸ h.guard)
  rw [← pc₁] at ending
  obtain ⟨u, t, path, ret, step, site, restored, value, final⟩ := ending
  exact ⟨t, ⟨_, .checked test, u, t, path, ret, step, rfl⟩, site, restored,
    value.trans value₁, final.trans mem⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck
