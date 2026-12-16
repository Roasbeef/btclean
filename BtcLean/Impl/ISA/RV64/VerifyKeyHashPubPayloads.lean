import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubCalls
import BtcLean.Impl.ISA.Core.CopyRange

/-!
  # The RV64 compact input after the scalar copies

  The left copy leaves the second source range unchanged.
  The right copy appends its 32 bytes after the first 32, below
  the guard and all saved registers.

  Checked claims:
  * Each copy preserves the saved words and remains within the DER scratch frame.
  * The two copies give the entire compact input from the two original scalars.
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

variable {second : Bool}

/-- All saved parser operands survive a call with the stated ABI. -/
theorem PairHeld.after {k : Nat → Word} (h : PairHeld r q) (keep : ParserKept q k) :
    PairHeld r k := by
  unfold ParserKept at keep
  simpa (disch := decide) only [PairHeld, DerLive, keep] using h

/-- Both destinations lie entirely inside the DER frame. -/
theorem ScalarMoved.frame (h : ScalarMoved second s t) : DerWrites s.mem t.mem := by
  intro p n gap _
  apply h.copied.1
  cases second
  · exact gap.storeField 824 32 (by decide)
  · exact gap.storeField 856 32 (by decide)

/-- Neither scalar copy touches the saved registers or stack guard. -/
theorem ScalarMoved.saved (h : ScalarMoved second s t) (old : DerSaved r s.mem) :
    DerSaved r t.mem := by
  have frame : ∀ p n, DisjointRead (scalarTarget second) 32 p n →
      readLE t.mem p n = readLE s.mem p n := h.copied.1
  cases second <;> simpa (disch := exact away (by decide)) only [DerSaved, frame] using old

/-- The first copy installs the left payload and preserves the second source. -/
theorem ScalarMoved.firstRange (h : ScalarMoved false s t) (fields : PairMemory s.mem left right)
    (len : left.length = 32) (count : right.length = 32) :
    Core.ScriptRange t.mem derInput (derInput + 32) left ∧
    Core.ScriptRange t.mem (signatureBuffer + 38) (signatureBuffer + 70) right := by
  obtain ⟨_, _, _, _, _, _, one, two⟩ := fields
  have copy := h.copied
  change Core.Copy.Prefix s.mem t.mem (signatureBuffer + 4) derInput 32 32 at copy
  refine ⟨⟨by rw [len]; rfl, one.bound, ?_⟩, ⟨two.span, two.bound, ?_⟩⟩
  · intro j hj
    rw [copy.2 j (by omega), one.contents j hj]
  · intro j hj
    rw [copy.1.byte (n := 32) (away (by decide)) (by omega : j < 32), two.contents j hj]

/-- The right copy completes a single 64-byte range in scalar order. -/
theorem ScalarMoved.input (h : ScalarMoved true s t)
    (one : Core.ScriptRange s.mem derInput (derInput + 32) left)
    (two : Core.ScriptRange s.mem (signatureBuffer + 38) (signatureBuffer + 70) right)
    (len : left.length = 32) (count : right.length = 32) :
    Core.ScriptRange t.mem derInput (derInput + 64) (left ++ right) := by
  have copy : Core.Copy.Prefix s.mem t.mem (signatureBuffer + 38) (derInput + word left.length)
      right.length right.length := by rw [len, count]; exact h.copied
  have header : Core.ScriptRange s.mem derInput (derInput + word left.length) left := by
    rw [len]
    exact one
  have total : (left ++ right).length = 64 := by rw [List.length_append, len, count]
  have out := copy.appendRange header two (by rw [total]; decide) (by rw [total]; decide)
  rw [total] at out
  exact out

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
