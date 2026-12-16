import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterMessageReach

/-!
  # The RV64 Reset entry and chaining words

  SignatureHash reuses its receiver for the second SHA-256 pass.
  Reset has a distinct instruction image. Its eight immediate
  values must reconstruct the same initial state as the constructor.

  Checked claims:
  * The linked entry loads and saves the process guard.
  * All eight checked word stores install the initial chaining state.
  * The caller's link, receiver and nonvolatile registers survive.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {bytes hash : List UInt8} {ret : Word} {entry : State} {body : TxBody}
open BtcLean.Sha256


/-- The Reset prologue allocates 32 bytes and spills the actual
process guard while preserving the caller's link and receiver. -/
theorem resetStart
    (mapped : Text.Mapped coreRV64Sha256ResetBase coreRV64Sha256Reset m)
    (ex : TextAccess permissions coreRV64Sha256ResetBase coreRV64Sha256Reset.size)
    (top : r 2 = hashFrame) (cell : readLE m 0xd04a98 8 = 0x6028)
    (guard : readLE m 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions ⟨coreRV64Sha256ResetBase, r, m⟩ (fun t =>
      t.pc = coreRV64Sha256ResetBase + 14 ∧ t.regs 2 = base ∧
      t.regs 13 = 0x6028 ∧ t.regs 1 = r 1 ∧ t.regs 10 = r 10 ∧
      (∀ j, j ∉ [2, 13, 14] → t.regs j = r j) ∧
      t.mem = store64 m (base + 8) 0xc0ffee) := by
  rv_window mapped ex
  change readLE m (coreRV64Sha256ResetBase + (6905858#64 + -952)) 8 = 0x6028 at cell
  rw [cell, guard, top]
  refine ⟨access (by decide), access (by decide), ?_⟩
  refine resumeStore ex (writableAt (by decide)) mapped ?_
  intro code
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

/-- The eight checked Reset stores install exactly the SHA-256
initial words and preserve every register except the temporary x14. -/
theorem resetWords
    (mapped : Text.Mapped coreRV64Sha256ResetBase coreRV64Sha256Reset m)
    (ex : TextAccess permissions coreRV64Sha256ResetBase coreRV64Sha256Reset.size)
    (receiver : r 10 = context) :
    CheckedArrives permissions ⟨coreRV64Sha256ResetBase + 14, r, m⟩ (fun t =>
      t.pc = coreRV64Sha256ResetBase + 96 ∧
      (∀ j, j ≠ 14 → t.regs j = r j) ∧ t.mem = shaWords m (r 10)) := by
  iterate 8
    rv_window mapped ex
    refine resumeStore ex ?_ mapped ?_
    · rw [receiver]
      exact writableAt (by decide)
    clear mapped
    intro mapped
  refine ⟨_, .refl, rfl, ?_, ?_⟩
  · intro j hj
    simp (config := { decide := true }) only [put_apply, ↓reduceIte, ite_eq_right hj]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
