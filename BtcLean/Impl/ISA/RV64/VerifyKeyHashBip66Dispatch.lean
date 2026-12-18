import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Rejected
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerEntry

/-!
  # The RV64 checker arguments after both encoding calls

  EvalChecksig loads the virtual method from the linked vtable.
  The signature version and flag word occupy separate registers.

  Checked claims:
  * The indirect call reaches the original checker with both vectors and the script code.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open Tokenizer (word)
open BtcLean.Secp256k1

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {p : Word} {xs : List UInt8}
  {i j a b : Nat} {ok : Bool}
open BtcLean.Script (Flags)
open VerifyWitness (away)
open VerifySequenceFixture (imageIndex executable kept)
open Scan (Framed)

variable {flags : Flags} {ptr address array : Word} {hash key : List UInt8}
  {s t : State} {n : Nat} {heap : Memory}
open VerifyWitness (sp)
open Verify (child)

variable {u v : State}

/-- The transaction checker receives the original object, signature
and key vectors, the inline script code and the base version. -/
def Inputs (flags : Flags) (array : Word) (q : Nat → Word) : Prop :=
  q 1 = coreRV64EvalCheckSigBase + 530 ∧ q 10 = 0x4800 ∧
    q 11 = array ∧ q 12 = array + 24 ∧ q 13 = checkFrame + 56 ∧ q 14 = 0 ∧
    q 24 = 1 ∧ Arguments flags array q

/-- The linked indirect call loads its function pointer through the
actual checker and reaches CheckECDSASignature with both stack vectors. -/
theorem dispatch
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (live : Arguments flags array q) (ok : q 10 = 1)
    (vptr : readLE m 0x4800 8 = coreRV64TransactionCheckerVTableBase + 16)
    (method : readLE m (coreRV64TransactionCheckerVTableBase + 16) 8 =
      coreRV64CheckECDSASignatureBase) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 508, q, m⟩ (fun t =>
      t.pc = coreRV64CheckECDSASignatureBase ∧ Inputs flags array t.regs ∧
      GlobalRegs q t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [ok, ite_eq_right (by decide)]
  rv_window mapped ex
  obtain ⟨top, version, mode, sig, pub, guard, err, dst, checker⟩ := live
  rw [checker, top]
  erw [vptr, method]
  exact ⟨access (by decide), access (by decide), _, .refl, rfl,
    ⟨rfl, rfl, sig, pub, rfl, version, rfl,
      ⟨top, version, mode, sig, pub, guard, err, dst, checker⟩⟩, ⟨rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
