import BtcLean.Impl.ISA.RV64.VerifyScriptMemory
import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Outcome

/-!
  # The helper's calls to the encoding checks for any signature version

  EvalChecksig keeps the version in x8 and the flag word in x9 while it
  calls the two encoding checks and then the checker.

  Checked claims:
  * Each linked call receives the documented arguments.
  * Both success branches follow the result register.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Script (Flags)
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (sp)
open Verify (child)
open KeyHash (CheckLive GlobalRegs checkFrame)
open KeyHash.Bip66 (argument)

set_option maxRecDepth 65536

variable {q r : Nat → Word} {m : Memory} {array version : Word} {flags : Flags}

/-- The registers that the helper keeps across its calls. -/
def Args (flags : Flags) (version array : Word) (q : Nat → Word) : Prop :=
  q 2 = checkFrame ∧ q 8 = version ∧ q 9 = argument flags ∧
  q 18 = array ∧ q 19 = array + 24 ∧ q 20 = 0x6028 ∧
  q 21 = 0x4000 ∧ q 22 = child sp + 202 ∧ q 23 = 0x4800

/-- The legacy registers are the instance for version zero. -/
theorem Args.ofLive (h : CheckLive array q (argument flags)) : Args flags 0 array q := h

/-- Every argument is in a preserved register. -/
theorem Args.restored (args : Args flags version array r) (abi : GetOp.Restored r q) :
    Args flags version array q := by
  obtain ⟨_, top, _, _, a, b, c, d, e, f, g, h, _⟩ := abi
  simpa only [Args, top, a, b, c, d, e, f, g, h] using args

/-- The first call passes the signature vector, the flags and the status pointer. -/
theorem callSignature (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (args : Args flags version array q) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 484, q, m⟩ (fun t =>
      t.pc = coreRV64CheckSignatureEncodingBase ∧ t.regs 1 = coreRV64EvalCheckSigBase + 494 ∧
      t.regs 10 = array ∧ t.regs 11 = argument flags ∧ t.regs 12 = 0x4000 ∧
      Args flags version array t.regs ∧ GlobalRegs q t.regs ∧ t.mem = m) := by
  obtain ⟨top, vers, mode, sig, pub, guard, err, result, checker⟩ := args
  rv_window mapped ex
  exact ⟨_, .refl, rfl, rfl, sig, mode, err,
    ⟨top, vers, mode, sig, pub, guard, err, result, checker⟩, ⟨rfl, rfl⟩, rfl⟩

/-- After a permitted signature the second call passes the key vector. -/
theorem callKey (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (live : Args flags version array q) (ok : q 10 = 1) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 494, q, m⟩ (fun t =>
      t.pc = coreRV64CheckPubKeyEncodingBase ∧ t.regs 1 = coreRV64EvalCheckSigBase + 508 ∧
      t.regs 10 = array + 24 ∧ t.regs 11 = argument flags ∧ t.regs 12 = checkFrame + 20 ∧
      t.regs 13 = 0x4000 ∧ Args flags version array t.regs ∧
      GlobalRegs q t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [ok, ite_eq_right (by decide)]
  rv_window mapped ex
  obtain ⟨top, vers, mode, sig, pub, guard, err, result, checker⟩ := live
  rw [top]
  exact ⟨_, .refl, rfl, rfl, pub, mode, rfl, err,
    ⟨top, vers, mode, sig, pub, guard, err, result, checker⟩, ⟨rfl, rfl⟩, rfl⟩

/-- The checker receives its object, both vectors, the script code and the version. -/
def CheckerArgs (flags : Flags) (version array : Word) (q : Nat → Word) : Prop :=
  q 1 = coreRV64EvalCheckSigBase + 530 ∧ q 10 = 0x4800 ∧
    q 11 = array ∧ q 12 = array + 24 ∧ q 13 = checkFrame + 56 ∧ q 14 = version ∧
    q 24 = 1 ∧ Args flags version array q

/-- After a permitted key the virtual call goes to the ECDSA method. -/
theorem callChecker (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (live : Args flags version array q) (ok : q 10 = 1)
    (vptr : readLE m 0x4800 8 = coreRV64TransactionCheckerVTableBase + 16)
    (method : readLE m (coreRV64TransactionCheckerVTableBase + 16) 8 =
      coreRV64CheckECDSASignatureBase) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 508, q, m⟩ (fun t =>
      t.pc = coreRV64CheckECDSASignatureBase ∧ CheckerArgs flags version array t.regs ∧
      GlobalRegs q t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [ok, ite_eq_right (by decide)]
  rv_window mapped ex
  obtain ⟨top, vers, mode, sig, pub, guard, err, dst, checker⟩ := live
  rw [checker, top]
  erw [vptr, method]
  exact ⟨access (by decide), access (by decide), _, .refl, rfl,
    ⟨rfl, rfl, sig, pub, rfl, vers, rfl,
      ⟨top, vers, mode, sig, pub, guard, err, dst, checker⟩⟩, ⟨rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck
