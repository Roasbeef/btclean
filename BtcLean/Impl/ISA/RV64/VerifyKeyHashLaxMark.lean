import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxUpper

/-!
  # The measured RV64 overflow marker

  Checked claims:
  * The second length selects the byte load or the direct empty-field branch.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 2048

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

open Core.SecpParse (shortContent compactField)
open BtcLean.Impl.ISA.TokenizerImages
open Short (Args)
variable {old : Nat → Word} {upper : Bool} {ptr stop : Word}

/-- The first scalar's significant length determines the marker,
including when the upper field is empty. -/
theorem mark {lo : Nat} (image : Linked m) (held : PairHeld r q)
    (len : q 23 = word n) (fit : n ≤ 520) :
    CheckedArrives permissions
      ⟨coreRV64ParseDerLaxBase + (if lo ≤ 32 then 316 else 514), q, m⟩ (fun t =>
        t.pc = coreRV64ParseDerLaxBase +
          (if n = 0 then (if lo ≤ 32 then 614 else 350) else 332) ∧
        PairHeld r t.regs ∧ t.regs 8 = (if lo ≤ 32 then 0 else 1) ∧
        t.regs 22 = q 22 ∧ t.regs 23 = word n ∧ t.mem = m) := by
  by_cases small : lo ≤ 32
  · rw [ite_eq_left small, ite_eq_left small, ite_eq_left small]
    obtain ⟨mapped, ex⟩ := image
    rv_window mapped ex
    by_cases nil : n = 0
    · subst n
      rw [len, ite_eq_right (by decide), ite_eq_left (by rfl)]
      rv_window mapped ex
      exact ⟨_, .refl, rfl, held, rfl, rfl, len, rfl⟩
    rw [len, ite_eq_left (bne_iff_ne.mpr (nonzero (by omega) fit)), ite_eq_right nil]
    exact ⟨_, .refl, rfl, held, rfl, rfl, len, rfl⟩
  rw [ite_eq_right small, ite_eq_right small, ite_eq_right small]
  obtain ⟨mapped, ex⟩ := image
  rv_window mapped ex
  by_cases nil : n = 0
  · subst n
    rw [len, ite_eq_right (by decide), ite_eq_left (by rfl)]
    rv_window mapped ex
    exact ⟨_, .refl, rfl, held, rfl, rfl, len, rfl⟩
  rw [len, ite_eq_left (bne_iff_ne.mpr (nonzero (by omega) fit)), ite_eq_right nil]
  exact ⟨_, .refl, rfl, held, rfl, rfl, len, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
