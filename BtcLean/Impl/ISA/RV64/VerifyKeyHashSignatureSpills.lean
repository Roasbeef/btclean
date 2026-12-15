import BtcLean.Impl.ISA.RV64.VerifyKeyHashEncodingMemory

/-!
  # The RV64 CheckSignatureEncoding save area

  The function saves two registers before reading the vector, then
  the rest of its callee saves and guard before testing any flags.

  Checked claims:
  * signatureSpills_first confines the initial writes below the caller.
  * signatureSpills_frame bounds the whole save area.
  * signatureSpills_words recovers the guard and eight incoming registers.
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

/-- The linked encoding routine reserves 96 bytes below the signature helper. -/
def encodingFrame : Word := checkFrame + -96

/-- The two stores before loading the signature length. -/
def firstSpills (m : Memory) (r : Nat → Word) : Memory :=
  store64 (store64 m (encodingFrame + 72) (r 9)) (encodingFrame + 40) (r 21)

/-- The complete local frame at the signature-size branch. -/
def signatureSpills (m : Memory) (r : Nat → Word) : Memory :=
  let m := store64 (firstSpills m r) (encodingFrame + 56) (r 19)
  let m := store64 m (encodingFrame + 88) (r 1)
  let m := store64 m (encodingFrame + 80) (r 8)
  let m := store64 m (encodingFrame + 64) (r 18)
  let m := store64 m (encodingFrame + 48) (r 20)
  let m := store64 m (encodingFrame + 32) (r 22)
  store64 m (encodingFrame + 24) 0xc0ffee

/-- The saved words that the linked epilogue reads back. -/
def EncodingSaved (r : Nat → Word) (m : Memory) : Prop :=
  readLE m (encodingFrame + 24) 8 = 0xc0ffee ∧
  readLE m (encodingFrame + 88) 8 = r 1 ∧ readLE m (encodingFrame + 80) 8 = r 8 ∧
  readLE m (encodingFrame + 72) 8 = r 9 ∧ readLE m (encodingFrame + 64) 8 = r 18 ∧
  readLE m (encodingFrame + 56) 8 = r 19 ∧ readLE m (encodingFrame + 48) 8 = r 20 ∧
  readLE m (encodingFrame + 40) 8 = r 21 ∧ readLE m (encodingFrame + 32) 8 = r 22

/-- A write confined to the encoding frame also respects the
common bound on nested calls below the signature helper. -/
theorem encodingInside (frame : Framed m heap encodingFrame 96) :
    Framed m heap deleteScratch 336 :=
  fun _ _ gap => frame _ _ (gap.storeField 240 96 (by decide))

/-- The first two stores are disjoint from the live signature vector. -/
theorem signatureSpills_first (m : Memory) (r : Nat → Word) :
    Framed m (firstSpills m r) encodingFrame 96 := by
  unfold firstSpills
  iterate 2
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The guard and saved-register writes all stay within the retired
scanner frame below the current helper. -/
theorem signatureSpills_frame (m : Memory) (r : Nat → Word) :
    Framed m (signatureSpills m r) encodingFrame 96 := by
  unfold signatureSpills
  iterate 7
    apply Framed.write
    · decide
  exact signatureSpills_first _ _

/-- The final frame contains the original caller values at every
read performed by the epilogue. -/
theorem signatureSpills_words (m : Memory) (r : Nat → Word) :
    EncodingSaved r (signatureSpills m r) := by
  simp (disch := decide) only [EncodingSaved, signatureSpills, firstSpills, store64,
    DisjointRead.read_field, Scan.read_eight, true_and]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
