import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubScratch

/-!
  # The checked RV64 call to the lax DER parser

  On successful SEC1 parsing, the verifier loads the vector start
  and end from the checker and subtracts them. This supplies the
  length after removing the final hash byte, even if it is zero.

  Checked claims:
  * Private verifier writes preserve the shortened vector.
  * The parser receives the shortened signature and a distinct output object.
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

/-- At the DER call the verifier retains its guard address, digest
pointer, context cell and the two separate output objects. -/
def DerHeld (r q : Nat → Word) : Prop :=
  PubLive r q ∧ q 8 = sigObject ∧ q 18 = hashResult ∧
  q 19 = coreRV64SecpContextSlotBase ∧ q 20 = pubObject

/-- The call passes the signature object, first byte and prefix length. -/
def DerEntry (r : Nat → Word) (signature : List UInt8) (t : State) : Prop :=
  t.pc = coreRV64ParseDerLaxBase ∧ t.regs 1 = coreRV64PubKeyVerifyBase + 140 ∧
  t.regs 10 = sigObject ∧ t.regs 11 = signatureBuffer ∧
  t.regs 12 = word signature.dropLast.length ∧ DerHeld r t.regs

/-- The verifier's private frame misses both the signature vector
and every byte of the signature buffer. -/
theorem PubWrites.shorter (h : PubWrites m heap) (bound : signature.length ≤ 520)
    (old : Core.Output.Holds m (deleteFrame + 8) signatureBuffer
      (signatureBuffer + word signature.length) signature.dropLast) :
    Core.Output.Holds heap (deleteFrame + 8) signatureBuffer
      (signatureBuffer + word signature.length) signature.dropLast := by
  have sep : DisjointRead 0x7000 (deleteFrame.toNat - 0x7000) (deleteFrame + 8) 24 :=
    away (by decide)
  refine ⟨old.1.after (fun j hj => h _ _ (sep.field j 8 hj)), ?_⟩
  intro j hj
  exact (Framed.byte h (n := 520) (away (by decide))
    (by rw [List.length_dropLast] at hj; omega : j < 520)).trans (old.2 j hj)

/-- Success at the SEC1 branch enters the linked lax parser using
the start and end pointers actually present in the shortened vector. -/
theorem pubDerCall
    (mapped : Text.Mapped coreRV64PubKeyVerifyBase coreRV64PubKeyVerify m)
    (ex : TextAccess permissions coreRV64PubKeyVerifyBase coreRV64PubKeyVerify.size)
    (held : PubHeld r q) (ok : q 10 = 1)
    (shorter : Core.Output.Holds m (deleteFrame + 8) signatureBuffer
      (signatureBuffer + word signature.length) signature.dropLast) :
    CheckedArrives permissions ⟨coreRV64PubKeyVerifyBase + 124, q, m⟩
      (fun t => DerEntry r signature t ∧ t.mem = m) := by
  obtain ⟨live, vec, dst, slot, pub⟩ := held
  obtain ⟨start, stop, _⟩ := shorter.1
  rv_window mapped ex
  rw [ok, ite_eq_right (by decide)]
  rv_window mapped ex
  rw [vec, live.1]
  refine ⟨access (by decide), access (by decide), ?_⟩
  erw [start, stop, BitVec.add_comm signatureBuffer, BitVec.add_sub_cancel]
  exact ⟨_, .refl, ⟨rfl, rfl, rfl, rfl, rfl, live, rfl, dst, slot, pub⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
