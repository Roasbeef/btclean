import BtcLean.Impl.ISA.RV64.VerifyKeyHashPublicHeader
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerSpills

/-!
  # Loading the key bounds in CheckECDSASignature

  The vector belongs to the caller. The method reads its two pointers
  before spilling any registers or testing for an empty public key.

  Checked claims:
  * Every nonempty bounded key reaches the tag load with the original
    pointers and a protected caller.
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

/-- The checker preserves the registers it did not spill and retains
the stack and guard addresses for all exits. -/
def CheckerLive (r q : Nat → Word) : Prop :=
  q 2 = deleteFrame ∧ q 20 = 0x6028 ∧ q 3 = r 3 ∧ q 4 = r 4 ∧
  q 24 = r 24 ∧ q 25 = r 25 ∧ q 26 = r 26 ∧ q 27 = r 27

/-- The public key bounds, checker, signature, script and version at
the first data read. -/
def CheckerLoaded (r q : Nat → Word) (address : Word) (n : Nat) : Prop :=
  CheckerLive r q ∧ q 16 = address ∧ q 17 = address + word n ∧
  q 10 = r 10 ∧ q 11 = r 11 ∧ q 13 = r 13 ∧ q 14 = r 14

/-- The linked prologue saves the caller and tests the bounds obtained
from the actual key vector. The two pointers differ for any legal push. -/
theorem checkerStart
    (mapped : Text.Mapped coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature m)
    (ex : TextAccess permissions coreRV64CheckECDSASignatureBase
      coreRV64CheckECDSASignature.size)
    (top : r 2 = checkFrame) (vector : SignatureHeader m (r 12) address n)
    (pos : 0 < n) (bound : n ≤ 520)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions ⟨coreRV64CheckECDSASignatureBase, r, m⟩ (fun t =>
      t.pc = coreRV64CheckECDSASignatureBase + 48 ∧
      CheckerLoaded r t.regs address n ∧ t.mem = checkerSpills m r) := by
  obtain ⟨first, last, lo, hi⟩ := vector
  rv_window mapped ex
  refine ⟨lo, hi, ?_⟩
  erw [first, last]
  rv_stores mapped ex as init with [top]
  refine ⟨access (by decide), ?_⟩
  change readLE m (coreRV64CheckECDSASignatureBase + 7024686#64) 8 = 0x6028 at cell
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, cell]
  rv_stores init ex as saved with []
  refine ⟨access (by decide), ?_⟩
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, guard]
  rv_stores saved ex as current with []
  rw [ite_eq_right (by simpa only [beq_iff_eq] using (payloadDistinct address pos bound).symm)]
  exact ⟨_, .refl, rfl, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
    rfl, rfl, rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
