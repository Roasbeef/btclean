import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerInspect
import BtcLean.Impl.ISA.RV64.VerifyKeyHashGrowthRequest
import BtcLean.Impl.ISA.RV64.VerifyScriptImage

/-!
  # The RV64 checker calls memcpy on the original key

  The copy destination occupies the local array below the guard.
  The saved parameter registers still refer to the caller's objects.

  Checked claims:
  * The checked call uses the given pointer, length and stack destination.
  * The relocation stub preserves every register the checker retains.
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

/-- The start of the public key copy inside the checker frame. -/
def checkedKey : Word := deleteFrame + 64

/-- The checker retains its previous live registers and the four
arguments it needs after copying the key. -/
def CheckerHeld (r q : Nat → Word) : Prop :=
  CheckerLive r q ∧ q 8 = r 10 ∧ q 9 = r 11 ∧ q 19 = r 13 ∧ q 18 = r 14 ∧
    q 22 = checkedKey

/-- The linked checker requests the exact key bytes in its local
array and sets the return address just before the second tag test. -/
theorem checkerCopyCall
    (mapped : Text.Mapped coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature m)
    (ex : TextAccess permissions coreRV64CheckECDSASignatureBase
      coreRV64CheckECDSASignature.size)
    (keep : CheckerLive r q) (src : q 16 = address) (len : q 12 = word n)
    (obj : q 8 = r 10) (sig : q 9 = r 11) (code : q 19 = r 13) (ver : q 18 = r 14) :
    CheckedArrives permissions ⟨coreRV64CheckECDSASignatureBase + 146, q, m⟩ (fun t =>
      t.pc = coreRV64MemcpyPLTBase ∧ t.regs 1 = coreRV64CheckECDSASignatureBase + 162 ∧
      t.regs 10 = checkedKey ∧ t.regs 11 = address ∧ t.regs 12 = word n ∧
      CheckerHeld r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [keep.1, src]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, len, ⟨keep, obj, sig, code, ver, rfl⟩, rfl⟩

/-- Neither scratch register used by the relocation stub overlaps a
register retained by the checker. -/
theorem CheckerHeld.stub {a : Nat → Word} (h : CheckerHeld r q)
    (same : ∀ j, j ≠ 6 → j ≠ 28 → a j = q j) : CheckerHeld r a := by
  unfold CheckerHeld CheckerLive
  simp (disch := decide) only [same]
  exact h

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
