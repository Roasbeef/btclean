import BtcLean.Impl.ISA.RV64.VerifyScriptDeleteReturn
import BtcLean.Impl.ISA.RV64.VerifyKeyHashReleaseBranches

/-!
  # Cleanup after FindAndDelete with any script code

  Back in the signature helper, a long signature push is freed. The match
  count then selects the test of CONST_SCRIPTCODE. With that flag clear
  every path reaches the encoding checks.

  Checked claims:
  * Removed.cleanup reaches the first encoding check for any match count.
  * cleaned joins the push, the deletion and this cleanup.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script
open VerifySequencePool (permissions)
open VerifySequenceFixture (access executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open KeyHash (CheckLive GlobalRegs PatternAt patternData pushObject releaseTest AtDelete ScriptPush
  LoopFrame plainLoop)
open Core.SequencePool (signatureBuffer)
open scoped KeyHash

set_option maxRecDepth 65536

variable {q : Nat → Word} {m : Memory} {removed : Nat} {array bits data ptr address : Word}
  {script code pattern signature key : List UInt8} {s t b out z₀ z : State} {n : Nat}

/-- The two signed tests agree on a small match count. -/
theorem positive_count (small : removed ≤ 10000) (pos : 0 < removed) :
    ¬(word removed).toInt ≤ (0 : Word).toInt := by
  have value := word_toNat (show removed < 2 ^ 64 by omega)
  rw [BitVec.toInt_eq_toNat_of_lt (x := word removed) (by omega), value,
    show (0 : Word).toInt = 0 from by decide]
  omega

/-- With CONST_SCRIPTCODE clear the match count does not matter. -/
theorem ignoreCount (clear : (bits >>> 16) &&& 1 = 0)
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (live : CheckLive array q bits) (count : q 24 = word removed) (small : removed ≤ 10000) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 406, q, m⟩ (fun t =>
      t.pc = coreRV64EvalCheckSigBase + 484 ∧ CheckLive array t.regs bits ∧
      GlobalRegs q t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [count]
  by_cases zero : removed = 0
  · subst zero
    exact ⟨_, .refl, rfl, live, ⟨rfl, rfl⟩, rfl⟩
  rw [ite_eq_right (by simpa using positive_count small (Nat.pos_of_ne_zero zero))]
  rv_window mapped ex
  obtain ⟨top, version, flags, sig, key, guard, err, dst, checker⟩ := live
  rw [flags]
  erw [clear]
  exact ⟨_, .refl, rfl, ⟨top, version, flags, sig, key, guard, err, dst, checker⟩, ⟨rfl, rfl⟩, rfl⟩

/-- The release loads the push's pointer from the second object. -/
theorem askRelease
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (live : CheckLive array q bits) (count : q 24 = word removed)
    (ptr : readLE m pushObject 8 = signatureBuffer) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 594, q, m⟩ (fun t =>
      t.pc = coreRV64FreePLTBase ∧ t.regs 1 = coreRV64EvalCheckSigBase + 604 ∧
      CheckLive array t.regs bits ∧ t.regs 24 = word removed ∧ t.regs 10 = signatureBuffer ∧
      GlobalRegs q t.regs ∧ t.mem = m) := by
  obtain ⟨top, version, flags, sig, key, guard, err, dst, checker⟩ := live
  rv_window mapped ex
  rw [top]
  erw [ptr]
  exact ⟨access (by decide), _, .refl, rfl, rfl,
    ⟨top, version, flags, sig, key, guard, err, dst, checker⟩, count, rfl, ⟨rfl, rfl⟩, rfl⟩

/-- After the free both signs of the count reach the encoding checks. -/
theorem released (clear : (bits >>> 16) &&& 1 = 0)
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (live : CheckLive array q bits) (count : q 24 = word removed) (small : removed ≤ 10000) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 604, q, m⟩ (fun t =>
      t.pc = coreRV64EvalCheckSigBase + 484 ∧ CheckLive array t.regs bits ∧
      GlobalRegs q t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [count]
  by_cases zero : removed = 0
  · subst zero
    rw [ite_eq_right (by decide)]
    rv_window mapped ex
    exact ⟨_, .refl, rfl, live, ⟨rfl, rfl⟩, rfl⟩
  rw [ite_eq_left (by simpa using positive_count small (Nat.pos_of_ne_zero zero))]
  rv_window mapped ex
  obtain ⟨top, version, flags, sig, key, guard, err, dst, checker⟩ := live
  rw [flags]
  erw [clear]
  exact ⟨_, .refl, rfl, ⟨top, version, flags, sig, key, guard, err, dst, checker⟩, ⟨rfl, rfl⟩, rfl⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Outside the three written regions the push keeps its bytes. -/
theorem Removed.keeps (h : Removed script code pattern s t) (old : PatternAt s.mem data n) :
    PatternAt t.mem data n := by
  obtain ⟨pos, bound, count, base, ptr⟩ := old
  exact ⟨pos, bound, (h.reads _ _ (away (by decide)) (away (by decide)) (away (by decide))).trans
    count, base, fun gt =>
      (h.reads _ _ (away (by decide)) (away (by decide)) (away (by decide))).trans (ptr gt)⟩

/-- The helper after its cleanup. -/
structure Cleared (array : Word) (bits : Word) (s t : State) : Prop where
  /-- Checked runs and answered requests lead here. -/
  path : Steps s t
  /-- Control is at the first encoding check. -/
  pc : t.pc = coreRV64EvalCheckSigBase + 484
  /-- The helper's arguments are still in their registers. -/
  live : CheckLive array t.regs bits
  /-- Both fixed registers are preserved. -/
  globals : GlobalRegs s.regs t.regs
  /-- The release changes no visible byte. -/
  mem : t.mem = s.mem

/-- Every deletion result leads to the first encoding check. -/
theorem Removed.cleanup (h : Removed script code pattern s t) (call : AtDelete array z₀ s bits)
    (clear : (bits >>> 16) &&& 1 = 0) (size : script.length ≤ 10000)
    (pat : PatternAt s.mem data n) : ∃ u, Cleared array bits t u := by
  have code := h.image.mapped size (imageIndex coreRV64EvalCheckSigBase) rfl (by decide +kernel)
  have ex := executable .checkSig (by decide +kernel)
  have pattern := h.keeps pat
  obtain ⟨removed, small, count₀⟩ := h.count
  obtain ⟨a, start, pc, live, count, fixed, mem⟩ :=
    releaseTest code ex (call.live.restored h.restored) count₀ pattern
  rw [← h.pc] at start
  obtain ⟨_, _, _, _, ptr⟩ := pattern
  by_cases short : n ≤ 28
  · rw [ite_eq_left short] at pc
    obtain ⟨u, path, last, regs, kept, same⟩ :=
      ignoreCount clear (start.mapped code ex.2) ex live count small
    rw [← pc] at path
    exact ⟨u, .checked (start.trans path), last, regs, fixed.trans kept, same.trans mem⟩
  rw [ite_eq_right short] at pc
  obtain ⟨u, path, pc₁, link, regs, count₁, arg, fixed₁, mem₁⟩ :=
    askRelease (start.mapped code ex.2) ex live count (mem.symm ▸ ptr (by omega))
  rw [← pc] at path
  obtain ⟨v, jump, entry, same, keep⟩ :=
    ((h.image.trace start).trace path).free size u.regs
  rw [← pc₁] at jump
  have link₁ : v.regs 1 = coreRV64EvalCheckSigBase + 604 :=
    (keep 1 (by decide) (by decide)).trans link
  have reply : respondDelete v = some ⟨v.regs 1, v.regs, v.mem⟩ :=
    (respondDelete_release entry link₁).trans
      (KeyHash.releaseReply entry link₁ ((keep 10 (by decide) (by decide)).trans arg))
  have held : CheckLive array v.regs bits := by
    simpa (disch := decide) only [CheckLive, keep] using regs
  have through : CheckedTrace permissions t v := (start.trans path).trans jump
  obtain ⟨w, last, pc₂, regs₂, fixed₂, mem₂⟩ := released clear (through.mapped code ex.2) ex held
    ((keep 24 (by decide) (by decide)).trans count₁) small
  rw [← link₁] at last
  have fixed₃ : GlobalRegs u.regs v.regs :=
    ⟨keep 3 (by decide) (by decide), keep 4 (by decide) (by decide)⟩
  exact ⟨w, (Steps.checked through).trans ((Steps.reply reply).append last), pc₂, regs₂,
    ((fixed.trans fixed₁).trans fixed₃).trans fixed₂, ((mem₂.trans same).trans mem₁).trans mem⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete
