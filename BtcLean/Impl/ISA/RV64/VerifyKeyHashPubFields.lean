import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubDerAfter
import BtcLean.Impl.ISA.Core.SecpCompact

/-!
  # Reading both integer fields from the RV64 DER buffer

  The signature can have any two 32-byte integer fields. Their
  lengths fix the header offsets and the two slices that the
  linked parser will copy into its compact scratch space.

  Checked claims:
  * All six tag and length bytes come from the shortened signature.
  * The two sources at offsets 4 and 38 contain the original fields.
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

/-- The shortened vector contains the two measured short-form headers
and the complete unmodified scalar payloads. -/
def PairMemory (m : Memory) (left right : List UInt8) : Prop :=
  readLE m signatureBuffer 1 = 48 ∧ readLE m (signatureBuffer + 1) 1 = 68 ∧
  readLE m (signatureBuffer + 2) 1 = 2 ∧ readLE m (signatureBuffer + 3) 1 = 32 ∧
  readLE m (signatureBuffer + 36) 1 = 2 ∧ readLE m (signatureBuffer + 37) 1 = 32 ∧
  Core.ScriptRange m (signatureBuffer + 4) (signatureBuffer + 36) left ∧
  Core.ScriptRange m (signatureBuffer + 38) (signatureBuffer + 70) right

/-- The two short-form INTEGER headers and both source ranges follow
from the bytes of the 70-byte signature prefix. -/
theorem pairMemory (h : Core.ScriptRange m signatureBuffer (signatureBuffer + 70) body)
    (pair : Pair32 body left right) : PairMemory m left right := by
  obtain ⟨ha, hb, rfl⟩ := pair
  rw [List.append_assoc, List.append_assoc] at h
  change Core.ScriptRange m signatureBuffer (signatureBuffer + 70)
    (48 :: 68 :: 2 :: 32 :: (left ++ 2 :: 32 :: right)) at h
  have fields := h.drop (k := 4) (by simp)
  change Core.ScriptRange m (signatureBuffer + 4) (signatureBuffer + 70)
    (left ++ 2 :: 32 :: right) at fields
  have second := fields.drop (k := left.length) (by simp)
  rw [List.drop_left, ha] at second
  refine ⟨h.opcode, (h.drop (k := 1) (by simp)).opcode,
    (h.drop (k := 2) (by simp)).opcode, (h.drop (k := 3) (by simp)).opcode,
    second.opcode, (second.drop (k := 1) (by simp)).opcode, ?_,
    second.drop (k := 2) (by simp)⟩
  refine ⟨by rw [ha]; rfl, by omega, ?_⟩
  intro i hi
  rw [fields.contents i (by simp; omega), List.getElem_append_left hi]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The compact initializer leaves the full shortened vector and
both integer payloads intact on every admissible reply. -/
theorem AtCompact.fields (init : AtCompact a b)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (pair : Pair32 signature.dropLast left right) (reply : CompactReply b c) :
    PairMemory c.mem left right := by
  have len : signature.dropLast.length = 70 := by simp [pair.2.2, pair.1, pair.2.1]
  have bound : signature.length ≤ 520 := by rw [List.length_dropLast] at len; omega
  have short := start.shorter
  rw [start.locals.2.1] at short
  obtain ⟨_, _, _, writes, _⟩ := init.resumed reply
  have kept := (h.writesBelow (der.scratch.trans writes.scratch)).shorter bound short
  exact pairMemory ⟨by rw [len]; rfl, by omega, kept.2⟩ pair

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
