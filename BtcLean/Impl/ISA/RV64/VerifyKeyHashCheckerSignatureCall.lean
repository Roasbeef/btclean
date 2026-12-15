import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerRetest

/-!
  # The RV64 checker allocates the signature copy

  The second tag test leads to the signature header. The two loaded
  pointers determine the request size. The empty and signed-overflow
  branches are ruled out by the original nonempty push and its bound.

  Checked claims:
  * The three initial vector fields occupy the low part of the frame.
  * The linked allocation receives the exact signature length.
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
open Verify (child)

open Core.SequencePool (headers)
open VerifySequenceFixture (readable regs releases)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open Tokenizer (Keeps)

variable {out : State}

/-- The signature vector starts with three zero pointers. -/
def clearSignature (m : Memory) : Memory :=
  store64 (store64 (store64 m (deleteFrame + 8) 0) (deleteFrame + 16) 0) (deleteFrame + 24) 0

/-- Clearing the three pointers writes only the first 32 bytes of the frame. -/
theorem clearSignature_frame (m : Memory) : Framed m (clearSignature m) deleteFrame 32 := by
  unfold clearSignature
  iterate 3
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- A legal nonempty signature reaches operator new with the exact
length read from the caller and the local signature header cleared. -/
theorem checkerSignatureCall
    (mapped : Text.Mapped coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature m)
    (ex : TextAccess permissions coreRV64CheckECDSASignatureBase
      coreRV64CheckECDSASignature.size)
    (held : CheckerHeld r q) (header : SignatureHeader m (q 9) ptr n)
    (pos : 0 < n) (bound : n ≤ 520) :
    CheckedArrives permissions ⟨coreRV64CheckECDSASignatureBase + 192, q, m⟩ (fun t =>
      t.pc = coreRV64OperatorNewBase ∧ t.regs 1 = coreRV64CheckECDSASignatureBase + 224 ∧
      t.regs 10 = word n ∧ t.regs 21 = word n ∧ CheckerHeld r t.regs ∧
      t.mem = clearSignature m) := by
  obtain ⟨first, last, lo, hi⟩ := header
  rv_window mapped ex
  refine ⟨hi, lo, ?_⟩
  erw [first, last]
  have top := held.1.1
  rv_stores mapped ex as cleared with [top]
  rw [BitVec.add_comm ptr, BitVec.add_sub_cancel]
  rw [ite_eq_right (by simpa only [beq_iff_eq, BitVec.add_comm] using
    (payloadDistinct ptr pos bound))]
  rv_window cleared ex
  have positive : ¬ (word n).toInt < (0 : Word).toInt := by
    simp only [word, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega
  rw [ite_eq_right (by simpa only [decide_eq_true_eq] using positive)]
  rv_window cleared ex
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, held, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
