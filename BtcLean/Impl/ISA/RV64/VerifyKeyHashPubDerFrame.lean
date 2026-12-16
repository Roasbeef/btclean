import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubDer

/-!
  # RV64 DER spills and the compact zero input

  The lax parser reserves 160 bytes below the public key verifier.
  The zero input covers offsets 8 through 71. The canary occupies
  bytes 72 through 79, followed by the saved registers.

  Checked claims:
  * All stores stay within the allocated frame.
  * The nine saved words and the canary survive the zero stores.
  * Each of the 64 bytes supplied to the compact parser is zero.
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

/-- The stack pointer on entry to the compact initialization service. -/
def derFrame : Word := pubFrame + -160

/-- The compact parser reads a temporary array in the DER frame. -/
def derInput : Word := derFrame + 8

/-- The link and eight nonvolatile words lie above the local guard. -/
def DerSaved (r : Nat → Word) (m : Memory) : Prop :=
  readLE m (derFrame + 152) 8 = r 1 ∧ readLE m (derFrame + 144) 8 = r 8 ∧
  readLE m (derFrame + 136) 8 = r 9 ∧ readLE m (derFrame + 128) 8 = r 18 ∧
  readLE m (derFrame + 120) 8 = r 19 ∧ readLE m (derFrame + 112) 8 = r 20 ∧
  readLE m (derFrame + 104) 8 = r 21 ∧ readLE m (derFrame + 96) 8 = r 22 ∧
  readLE m (derFrame + 88) 8 = r 23 ∧ readLE m (derFrame + 72) 8 = 0xc0ffee

/-- Eight linked doubleword stores clear the complete compact input. -/
def derZero (m : Memory) : Memory :=
  let m := store64 m (derFrame + 8) 0
  let m := store64 m (derFrame + 16) 0
  let m := store64 m (derFrame + 24) 0
  let m := store64 m (derFrame + 32) 0
  let m := store64 m (derFrame + 40) 0
  let m := store64 m (derFrame + 48) 0
  let m := store64 m (derFrame + 56) 0
  store64 m (derFrame + 64) 0

/-- The DER prologue spills eight saved registers, the link and
the process guard before initializing the scalar buffer. -/
def derSave (m : Memory) (r : Nat → Word) : Memory :=
  let m := store64 m (derFrame + 112) (r 20)
  let m := store64 m (derFrame + 128) (r 18)
  let m := store64 m (derFrame + 120) (r 19)
  let m := store64 m (derFrame + 104) (r 21)
  let m := store64 m (derFrame + 144) (r 8)
  let m := store64 m (derFrame + 136) (r 9)
  let m := store64 m (derFrame + 72) 0xc0ffee
  let m := store64 m (derFrame + 152) (r 1)
  let m := store64 m (derFrame + 96) (r 22)
  let m := store64 m (derFrame + 88) (r 23)
  derZero m

/-- All 18 writes lie within the parser's own 160-byte frame. -/
theorem derSave_frame (m : Memory) (r : Nat → Word) :
    Framed m (derSave m r) derFrame 160 := by
  unfold derSave derZero
  iterate 18
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- Loading each saved word recovers its value before the call. -/
theorem derSave_words (m : Memory) (r : Nat → Word) : DerSaved r (derSave m r) := by
  simp (disch := decide) only [DerSaved, derSave, derZero, store64, DisjointRead.read_field,
    Scan.read_eight, true_and]

/-- The input to the compact parser consists entirely of zero bytes. -/
theorem derZero_bytes (m : Memory) :
    ∀ j, ∀ hj : j < zero.length, derZero m (derInput + word j) = zero[j].toBitVec := by
  intro j hj
  simp only [Core.SecpParse.zero, List.length_replicate] at hj
  interval_cases j <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
