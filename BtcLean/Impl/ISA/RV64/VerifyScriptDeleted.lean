import BtcLean.Impl.ISA.RV64.VerifyScriptDeleteReturn

/-!
  # The whole call of the RV64 deletion routine

  Checked claims:
  * Every call with a stored script code and an encoded signature returns
    to its caller. The object then holds the reference deletion.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script
open Spend (codeSlice)
open VerifySequencePool (permissions)
open VerifySequenceFixture (access executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open KeyHash (deleteFrame deleteScratch codeObject codeBuffer codeCount CountRegs DeleteSaved
  ScriptImage HeldCode heldData AtDelete checkFrame deleteReturn StoredCode)
open scoped KeyHash

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {size idx len removed : Nat} {array bits data : Word}
  {script code pattern kept result : List UInt8} {s t z₀ z : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The whole call of the deletion routine, from its linked call to its
checked return into the signature helper. -/
structure Removed (script code pattern : List UInt8) (s t : State) : Prop where
  /-- The path ends in a decoded and checked return. -/
  path : ∃ u, Steps s u ∧ Returns permissions u (· = t)
  /-- Control returns to the next instruction of the actual caller. -/
  pc : t.pc = coreRV64EvalCheckSigBase + 396
  /-- The registers outside the volatile set are restored. -/
  restored : GetOp.Restored s.regs t.regs
  /-- The result register holds a match count that fits the script limit. -/
  count : ∃ removed ≤ 10000, t.regs 10 = word removed
  /-- One of two buffers may hold a long result. -/
  held : ∃ buffer, (buffer = codeBuffer ∨ buffer = resultBuffer) ∧
    HeldCode buffer (findAndDelete code pattern) t.mem
  /-- The linked image is intact. -/
  image : ScriptImage script t.mem
  /-- All other memory is unchanged. -/
  reads : CutReads s.mem t.mem

/-- Every call from the signature helper with a stored script code and
a nonempty pattern leaves the reference deletion in the caller's object. -/
theorem remove (call : AtDelete array z₀ z bits)
    (inputs : Inputs script code pattern data z.mem) :
    ∃ t, Removed script code pattern z t := by
  have ex := executable .findAndDelete (by decide +kernel)
  obtain ⟨s, enter, frame, loop⟩ := enter call inputs
  obtain ⟨t, final, last, count, steps, reads, scanned, joined⟩ :=
    Loop.scan (idx := 0) (n := 0) loop (by omega) (by simp) (by omega) (by simp)
  have whole : final ++ code.drop last = findAndDeleteFrom pattern code := by
    simpa [codeSlice] using joined
  have reads₁ : Reads z.mem t.mem := (Reads.frame frame).trans reads
  have run : Steps z t := (Steps.checked enter).trans steps
  have limit := inputs.code.bound
  have within := scanned.bound
  have few := scanned.few
  have short := scanned.short
  have ending : ∃ w, Steps z w ∧ Leaving script code pattern z.regs z.mem w := by
    by_cases none : count = 0
    · subst none
      obtain ⟨w, tail, done⟩ := scanned.leave whole reads₁
      exact ⟨w, run.trans tail, done⟩
    obtain ⟨u, room, roomy, reads₂⟩ := scanned.room (Nat.pos_of_ne_zero none)
    obtain ⟨v, join, full, reads₃⟩ := roomy.join (by omega) (by omega)
    obtain ⟨w, tail, done⟩ :=
      full.leave whole (by omega) ((reads₁.trans reads₂).trans reads₃)
    exact ⟨w, run.trans (room.trans (join.trans tail)), done⟩
  obtain ⟨w, path, pc, image, saved, ⟨removed, small, regs⟩, held, reads₂⟩ := ending
  have code' := image.mapped inputs.size (imageIndex coreRV64FindAndDeleteBase) rfl
    (by decide +kernel)
  have guard : readLE w.mem 0x6028 8 = 0xc0ffee :=
    (reads₂ _ _ (away (by decide)) (away (by decide)) (away (by decide))).trans inputs.guard
  obtain ⟨pre, u, back, decoded, jump, pc', restored, found, mem⟩ :=
    deleteReturn code' ex regs saved call.live.1 (by rw [call.link]; decide)
      (image.field inputs.size rfl (by decide)) guard
  rw [← pc] at back
  have pos := inputs.count.1
  have same : findAndDelete code pattern = findAndDeleteFrom pattern code :=
    ite_eq_right (List.ne_nil_of_length_pos pos)
  exact ⟨u, ⟨w, path, pre, u, back, decoded, jump, rfl⟩, pc'.trans call.link, restored,
    ⟨removed, small, found⟩, by rw [mem, same]; exact held, mem.symm ▸ image, mem.symm ▸ reads₂⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete
