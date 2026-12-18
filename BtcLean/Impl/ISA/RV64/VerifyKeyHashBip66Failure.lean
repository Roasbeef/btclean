import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Accepted
import BtcLean.Impl.ISA.RV64.VerifyKeyHashHelperReturn

/-!
  # The RV64 CHECKSIG return on invalid DER

  An encoding error aborts CHECKSIG before the public key or
  ECDSA checks. The result byte in EvalScript remains untouched.

  Checked claims:
  * The zero encoding bit returns zero to EvalScript at the saved link.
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

/-- The zero result branches around the public key and signature
checks. Both inline script sizes return zero at the saved link. -/
theorem rejectEncoding
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (top : r 2 = child sp) (even : r 1 &&& ~~~1 = r 1)
    (zero : q 10 = 0) (stack : q 2 = checkFrame) (cell : q 20 = 0x6028)
    (fixed : GlobalRegs r q) (saved : CheckSaved r m)
    (length : readLE m (checkFrame + 84) 4 = word n) (bound : n ≤ 25)
    (guard : readLE m 0x6028 8 = 0xc0ffee) :
    Returns permissions ⟨coreRV64EvalCheckSigBase + 494, q, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 0 ∧ t.mem = m) := by
  have exec : Need (some permissions)
      (fun p => TextAccess p coreRV64EvalCheckSigBase
        coreRV64EvalCheckSig.size) := Need.some.mpr ex
  obtain ⟨link, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, canary⟩ := saved
  have branch : CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 494, q, m⟩
      (· = ⟨coreRV64EvalCheckSigBase + 430, q, m⟩) := by
    rv_window mapped ex
    rw [zero, ite_eq_left (by decide)]
    exact ⟨_, .refl, rfl⟩
  obtain ⟨_, path, rfl⟩ := branch
  apply Returns.prepend path
  change RunToRetC (some permissions) _ _
  rv_block mapped
  rw [stack, length, Tokenizer.extend_small (by omega)]
  refine ⟨access (by decide), ?_⟩
  have fit : (word n).toNat ≤ (28 : Word).toNat := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show (28 : Word).toNat = 28 from rfl]
    omega
  rw [ite_eq_right (by simpa only [decide_eq_true_eq] using Nat.not_lt_of_ge fit)]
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

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
