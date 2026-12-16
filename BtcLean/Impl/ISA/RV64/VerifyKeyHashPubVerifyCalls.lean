import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubPairSingle

/-!
  # The RV64 normalization and verification calls

  The verifier uses the same pointer as normalization input and
  output. Its next call reloads the context and passes the resulting
  signature, the original hash result and the parsed key.

  Checked claims:
  * The two linked calls select the actual verifier objects and context.
  * The verifier converts the integer response to a Boolean and restores its frame.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open BtcLean.Secp256k1
open Core.SecpParse (KeyResult keyResult keyCode keyOutput keyOutput_length ZeroResult zero)
open VerifySequenceFixture (readable writable executable)

variable {encode : Point → Vector UInt8 64} {output : List UInt8} {code : Nat}

open Core.SequencePool (signatureBuffer)
variable {a b c out : State}

open Core.SecpParse (Pair32 CompactResult compactCode compactOutput)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {left right body : List UInt8} {p z y x d e f g : State}

open Core.SecpParse (compactResult NormalizeResult VerifyResult Faithful)
variable {sig : Nat → Nat → Vector UInt8 64} {pairBytes normBytes keyBytes : List UInt8}

/-- After DER success the linked call normalizes the signature in place. -/
theorem callNormalize
    (mapped : Text.Mapped coreRV64PubKeyVerifyBase coreRV64PubKeyVerify m)
    (ex : TextAccess permissions coreRV64PubKeyVerifyBase coreRV64PubKeyVerify.size)
    (live : DerHeld r q) (ok : q 10 = 1)
    (slot : readLE m coreRV64SecpContextSlotBase 8 = coreRV64SecpContextBase) :
    CheckedArrives permissions ⟨coreRV64PubKeyVerifyBase + 140, q, m⟩ (fun t =>
      t.pc = coreRV64SecpSignatureNormalizeBase ∧ t.regs 1 = coreRV64PubKeyVerifyBase + 154 ∧
      t.regs 10 = coreRV64SecpContextBase ∧ t.regs 11 = sigObject ∧ t.regs 12 = sigObject ∧
      DerHeld r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [ok, ite_eq_right (by decide)]
  rv_window mapped ex
  rw [live.2.2.2.1, slot]
  exact ⟨access (by decide), _, .refl, rfl, rfl, rfl, live.2.1, live.2.1, live, rfl⟩

/-- The verifier ignores the normalization status and selects the
signature, digest and public key in the next three argument registers. -/
theorem callVerify
    (mapped : Text.Mapped coreRV64PubKeyVerifyBase coreRV64PubKeyVerify m)
    (ex : TextAccess permissions coreRV64PubKeyVerifyBase coreRV64PubKeyVerify.size)
    (live : DerHeld r q)
    (slot : readLE m coreRV64SecpContextSlotBase 8 = coreRV64SecpContextBase) :
    CheckedArrives permissions ⟨coreRV64PubKeyVerifyBase + 154, q, m⟩ (fun t =>
      t.pc = coreRV64SecpVerifyBase ∧ t.regs 1 = coreRV64PubKeyVerifyBase + 168 ∧
      t.regs 10 = coreRV64SecpContextBase ∧ t.regs 11 = sigObject ∧ t.regs 12 = hashResult ∧
      t.regs 13 = pubObject ∧ PubLive r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [live.2.2.2.1, slot]
  exact ⟨access (by decide), _, .refl, rfl, rfl, rfl, live.2.1,
    live.2.2.1, live.2.2.2.2, live.1, rfl⟩

/-- For either verification outcome, the linked SLTU and return
leave its Boolean in the result register and restore the caller. -/
theorem pubVerified
    (mapped : Text.Mapped coreRV64PubKeyVerifyBase coreRV64PubKeyVerify m)
    (ex : TextAccess permissions coreRV64PubKeyVerifyBase coreRV64PubKeyVerify.size)
    (live : PubLive r q) (saved : PubSaved r m)
    (top : r 2 = deleteFrame) (even : r 1 &&& ~~~1 = r 1)
    (guard : readLE m 0x6028 8 = 0xc0ffee) (ok : Bool)
    (result : q 10 = if ok then 1 else 0) :
    Returns permissions ⟨coreRV64PubKeyVerifyBase + 168, q, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧
      t.regs 10 = (if ok then 1 else 0) ∧ t.mem = m) := by
  have exec : Need (some permissions)
      (fun p => TextAccess p coreRV64PubKeyVerifyBase coreRV64PubKeyVerify.size) :=
    Need.some.mpr ex
  change RunToRetC (some permissions) _ _
  rv_block mapped
  rw [result]
  cases ok
  · exact pubReturn (q := put q 10 0) mapped ex live saved top even guard
  · exact pubReturn (q := put q 10 1) mapped ex live saved top even guard

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
