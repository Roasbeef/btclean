import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerTag

/-!
  # Checking the total public key length

  The subtraction uses the begin and end pointers of the key vector.
  Neither size can wrap the 64-bit word comparison.

  Checked claims:
  * The length test succeeds exactly when the proposed size equals
    the actual number of key bytes.
  * The comparison does not modify the candidate size for the copy.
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

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)

/-- Once the tag has selected its size, the length branch reaches the
copy only if the key contains exactly that many bytes. -/
theorem checkerLength
    (mapped : Text.Mapped coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature m)
    (ex : TextAccess permissions coreRV64CheckECDSASignatureBase
      coreRV64CheckECDSASignature.size)
    (sel : CheckerSelected r q address n)
    (size : q 15 = word width) (count : q 12 = word width)
    (bound : n ≤ 520) (limit : width ≤ 65) :
    CheckedArrives permissions ⟨coreRV64CheckECDSASignatureBase + 98, q, m⟩ (fun t =>
      t.pc = coreRV64CheckECDSASignatureBase + (if n = width then 146 else 106) ∧
      CheckerLive r t.regs ∧ t.regs 16 = address ∧ t.regs 12 = word width ∧
      t.regs 8 = r 10 ∧ t.regs 9 = r 11 ∧ t.regs 19 = r 13 ∧ t.regs 18 = r 14 ∧
      t.mem = m) := by
  have eq : (word width == word n) = true ↔ n = width := by
    rw [beq_iff_eq]
    constructor
    · intro same
      have h := congrArg BitVec.toNat same
      rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : width < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at h
      exact h.symm
    · rintro rfl
      rfl
  obtain ⟨live, lo, hi, checker, sig, code, version⟩ := sel
  rv_window mapped ex
  rw [size, hi, lo, BitVec.add_comm address, BitVec.add_sub_cancel]
  refine ⟨_, .refl, ?_, live, lo, count, checker, sig, code, version, rfl⟩
  by_cases same : n = width
  · rw [ite_eq_left (eq.mpr same), ite_eq_left same]
    rfl
  rw [ite_eq_right (eq.not.mpr same), ite_eq_right same]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
