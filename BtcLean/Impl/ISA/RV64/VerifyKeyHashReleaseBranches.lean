import BtcLean.Impl.ISA.RV64.VerifyKeyHashReleaseCheck

/-!
  # The two RV64 pattern cleanup paths

  A large encoded signature cannot match the hash push. An inline
  pattern can match, but the zero flag word leaves the removal legal.

  Checked claims:
  * inlineNext reaches the encoding checks on either inline count.
  * callFree passes the original allocation to the linked free stub.
  * freedNext resumes after the release with zero deletions.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}

/-- The inline path proceeds to encoding when CONST_SCRIPTCODE is clear. -/
theorem inlineNextWith {bits : Word}
    (clear : (bits >>> 16) &&& 1 = 0)
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (live : CheckLive array q bits) (count : q 24 = word removed) (bound : removed ≤ 1) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 406, q, m⟩ (fun t =>
      t.pc = coreRV64EvalCheckSigBase + 484 ∧ CheckLive array t.regs bits ∧
      GlobalRegs q t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [count]
  interval_cases removed
  · rw [ite_eq_left (by decide)]
    exact ⟨_, .refl, rfl, live, ⟨rfl, rfl⟩, rfl⟩
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  obtain ⟨top, version, flags, sig, key, guard, err, dst, checker⟩ := live
  rw [flags]
  erw [clear]
  exact ⟨_, .refl, rfl, ⟨top, version, flags, sig, key, guard, err, dst, checker⟩, ⟨rfl, rfl⟩, rfl⟩

/-- With flags clear the inline path proceeds to signature encoding
whether the scanner found zero matches or one. -/
theorem inlineNext
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (live : CheckLive array q 0) (count : q 24 = word removed) (bound : removed ≤ 1) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 406, q, m⟩ (fun t =>
      t.pc = coreRV64EvalCheckSigBase + 484 ∧ CheckLive array t.regs 0 ∧
      GlobalRegs q t.regs ∧ t.mem = m) := by
  exact inlineNextWith (bits := 0) (by decide) mapped ex live count bound

/-- The release loads the pattern pointer from the second object.
The call preserves the scan count and the interpreter arguments. -/
theorem callFree {bits : Word}
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (live : CheckLive array q bits) (count : q 24 = 0)
    (ptr : readLE m pushObject 8 = signatureBuffer) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 594, q, m⟩ (fun t =>
      t.pc = coreRV64FreePLTBase ∧ t.regs 1 = coreRV64EvalCheckSigBase + 604 ∧
      CheckLive array t.regs bits ∧ t.regs 24 = 0 ∧ t.regs 10 = signatureBuffer ∧
      GlobalRegs q t.regs ∧ t.mem = m) := by
  obtain ⟨top, version, flags, sig, key, guard, err, dst, checker⟩ := live
  rv_window mapped ex
  rw [top]
  erw [ptr]
  exact ⟨access (by decide), _, .refl, rfl, rfl,
    ⟨top, version, flags, sig, key, guard, err, dst, checker⟩, count, rfl, ⟨rfl, rfl⟩, rfl⟩

/-- The zero count after a release skips the flag check and joins
the same encoding site as the inline branch. -/
theorem freedNext {bits : Word}
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (live : CheckLive array q bits) (count : q 24 = 0) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 604, q, m⟩ (fun t =>
      t.pc = coreRV64EvalCheckSigBase + 484 ∧ CheckLive array t.regs bits ∧
      GlobalRegs q t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [count, ite_eq_right (by decide)]
  rv_window mapped ex
  exact ⟨_, .refl, rfl, live, ⟨rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
