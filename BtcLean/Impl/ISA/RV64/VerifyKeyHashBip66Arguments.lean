import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Check
import BtcLean.Impl.ISA.RV64.VerifyKeyHashSignatureCheck

/-!
  # The RV64 EvalChecksig encoding arguments

  The signature call takes its flag word from the enclosing
  helper's x9. The return link is determined by the decoded call.

  Checked claims:
  * The encoding arguments are the original two-slot caller values.
  * Restoration preserves the entire consensus word.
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

/-- EvalChecksig retains both vector pointers, base version,
consensus word, guard, error and result pointers and checker. -/
def Arguments (flags : Flags) (array : Word) (q : Nat → Word) : Prop :=
  q 2 = checkFrame ∧ q 8 = 0 ∧ q 9 = argument flags ∧
  q 18 = array ∧ q 19 = array + 24 ∧ q 20 = 0x6028 ∧
  q 21 = 0x4000 ∧ q 22 = child sp + 202 ∧ q 23 = 0x4800

/-- The original clear-flag arguments are the zero-word instance. -/
theorem clear : Arguments .none array q ↔ CheckLive array q := by
  rw [Arguments, argument, Spend.consensus_flag_examples.2.1]
  rfl

/-- Each argument survives a callee that restores its preserved
registers. The complete flag word stays in x9. -/
theorem Arguments.restored (args : Arguments flags array r) (abi : GetOp.Restored r q) :
    Arguments flags array q := by
  obtain ⟨_, top, _, _, a, b, c, d, e, f, g, h, _⟩ := abi
  simpa only [Arguments, top, a, b, c, d, e, f, g, h] using args

/-- The checked call copies the original flags, vector and error
pointer and saves the actual return link in x1. -/
theorem call (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (args : Arguments flags array q) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 484, q, m⟩ (fun t =>
      t.pc = coreRV64CheckSignatureEncodingBase ∧ t.regs 1 = coreRV64EvalCheckSigBase + 494 ∧
      t.regs 10 = array ∧ t.regs 11 = argument flags ∧ t.regs 12 = 0x4000 ∧
      Arguments flags array t.regs ∧ GlobalRegs q t.regs ∧ t.mem = m) := by
  obtain ⟨top, version, mode, sig, pub, guard, err, result, checker⟩ := args
  rv_window mapped ex
  exact ⟨_, .refl, rfl, rfl, sig, mode, err,
    ⟨top, version, mode, sig, pub, guard, err, result, checker⟩, ⟨rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
