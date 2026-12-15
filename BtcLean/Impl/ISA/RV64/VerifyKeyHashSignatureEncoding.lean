import BtcLean.Impl.ISA.RV64.VerifyKeyHashSignatureSpills

/-!
  # RV64 CheckSignatureEncoding with clear verification flags

  The helper takes the nonempty branch using the measured begin
  and end pointers. Three flag masks then bypass the optional strict
  encoding checks. The verifier still has to check the signature.

  Checked claims:
  * signatureEncoding reaches the success block with the original saved state.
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

/-- The first encoding test only writes caller-saved registers and
the saved registers that the epilogue subsequently reloads. -/
def EncodingLive (r q : Nat → Word) : Prop :=
  q 2 = encodingFrame ∧ q 19 = 0x6028 ∧ q 3 = r 3 ∧ q 4 = r 4 ∧
  q 23 = r 23 ∧ q 24 = r 24 ∧ q 25 = r 25 ∧ q 26 = r 26 ∧ q 27 = r 27

/-- A nonempty signature reaches the true return block after all
three checks of the original zero flag word. -/
theorem signatureEncoding
    (mapped : Text.Mapped coreRV64CheckSignatureEncodingBase coreRV64CheckSignatureEncoding m)
    (ex : TextAccess permissions coreRV64CheckSignatureEncodingBase
      coreRV64CheckSignatureEncoding.size)
    (top : r 2 = checkFrame) (flags : r 11 = 0)
    (vector : SignatureHeader (firstSpills m r) (r 10) ptr n)
    (pos : 0 < n) (bound : n ≤ 520)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions ⟨coreRV64CheckSignatureEncodingBase, r, m⟩ (fun t =>
      t.pc = coreRV64CheckSignatureEncodingBase + 104 ∧ EncodingLive r t.regs ∧
      t.mem = signatureSpills m r) := by
  obtain ⟨first, last, lo, hi⟩ := vector
  rv_window mapped ex
  rv_stores mapped ex as init with [top]
  refine ⟨hi, lo, ?_⟩
  erw [last, first]
  rv_stores init ex as middle with []
  refine ⟨access (by decide), ?_⟩
  change readLE m (coreRV64CheckSignatureEncodingBase + 7061726#64) 8 = 0x6028 at cell
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, cell]
  rv_stores middle ex as saved with []
  refine ⟨access (by decide), ?_⟩
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, guard]
  rv_stores saved ex as current with []
  rw [ite_eq_right (by simpa only [beq_iff_eq] using (payloadDistinct ptr pos bound).symm)]
  rv_window current ex
  rw [flags, ite_eq_right (by decide)]
  rv_window current ex
  rw [flags, ite_eq_right (by decide)]
  rv_window current ex
  exact ⟨_, .refl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
