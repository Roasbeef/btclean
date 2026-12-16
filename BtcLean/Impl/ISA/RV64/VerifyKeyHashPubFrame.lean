import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubImage

/-!
  # The RV64 CPubKey::Verify frame

  The verifier uses 192 bytes below the checker. The first two
  64-byte slots hold the parsed public key and signature. The
  canary and six spills are above both parser destinations.

  Checked claims:
  * The stores preserve every byte outside the local frame.
  * The canary, link and saved registers have their original values.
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

/-- The verifier's stack pointer after allocating the frame. -/
def pubFrame : Word := deleteFrame + -192

/-- The public key destination begins eight bytes above the stack pointer. -/
def pubObject : Word := pubFrame + 8

/-- The signature object follows the parsed public key. -/
def sigObject : Word := pubFrame + 72

/-- The saved words needed to leave the verifier through the original link. -/
def PubSaved (r : Nat → Word) (m : Memory) : Prop :=
  readLE m (pubFrame + 184) 8 = r 1 ∧
  readLE m (pubFrame + 176) 8 = r 8 ∧
  readLE m (pubFrame + 168) 8 = r 9 ∧
  readLE m (pubFrame + 160) 8 = r 18 ∧
  readLE m (pubFrame + 152) 8 = r 19 ∧
  readLE m (pubFrame + 144) 8 = r 20 ∧
  readLE m (pubFrame + 136) 8 = 0xc0ffee

/-- The linked prologue saves six words and then the loaded guard. -/
def pubSave (m : Memory) (r : Nat → Word) : Memory :=
  let m := store64 m (pubFrame + 176) (r 8)
  let m := store64 m (pubFrame + 168) (r 9)
  let m := store64 m (pubFrame + 160) (r 18)
  let m := store64 m (pubFrame + 184) (r 1)
  let m := store64 m (pubFrame + 152) (r 19)
  let m := store64 m (pubFrame + 144) (r 20)
  store64 m (pubFrame + 136) 0xc0ffee

/-- Every store fits within the local 192 bytes. -/
theorem pubSave_frame (m : Memory) (r : Nat → Word) :
    Framed m (pubSave m r) pubFrame 192 := by
  unfold pubSave
  iterate 7
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- Reading the seven slots recovers the caller words and guard. -/
theorem pubSave_words (m : Memory) (r : Nat → Word) : PubSaved r (pubSave m r) := by
  simp (disch := decide) only [PubSaved, pubSave, store64, DisjointRead.read_field,
    Scan.read_eight, true_and]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
