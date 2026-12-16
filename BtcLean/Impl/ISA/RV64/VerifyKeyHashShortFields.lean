import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubFirst
import BtcLean.Impl.ISA.Core.SecpShortReadback

/-!
  # Variable-width INTEGER fields in the RV64 DER input

  Use the first measured field length to locate the second tag.
  The compact initializer may change the output object. The two
  inputs remain in the original signature buffer.

  Checked claims:
  * All six header bytes and both complete slices come from the same input.
  * Every admitted compact initialization reply preserves those bytes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}

open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)
open Core.SecpParse (ShortPair shortContent shortBody compactField shortByte)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {ptr address array : Word} {hash signature key : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c d e f g : State} {left right body : List UInt8}
  {pad skip : Nat}


/-- The short headers name both exact payload lengths, including any leading zeros. -/
def Fields (m : Memory) (xs ys : List UInt8) : Prop :=
  let pos := signatureBuffer + 4 + word xs.length
  readLE m signatureBuffer 1 = 48 ∧
  readLE m (signatureBuffer + 1) 1 = word (4 + xs.length + ys.length) ∧
  readLE m (signatureBuffer + 2) 1 = 2 ∧
  readLE m (signatureBuffer + 3) 1 = word xs.length ∧
  readLE m pos 1 = 2 ∧ readLE m (pos + 1) 1 = word ys.length ∧
  Core.ScriptRange m (signatureBuffer + 4) pos xs ∧
  Core.ScriptRange m (pos + 2) (pos + 2 + word ys.length) ys

private theorem fields {xs ys : List UInt8} {stop : Word}
    (fit : 4 + xs.length + ys.length < 128)
    (h : Core.ScriptRange m signatureBuffer stop
      (48 :: UInt8.ofNat (4 + xs.length + ys.length) :: 2 :: UInt8.ofNat xs.length ::
        (xs ++ 2 :: UInt8.ofNat ys.length :: ys))) : Fields m xs ys := by
  have rest := h.drop (k := 4) (by simp)
  change Core.ScriptRange m (signatureBuffer + 4) stop
    (xs ++ 2 :: UInt8.ofNat ys.length :: ys) at rest
  have next := rest.drop (k := xs.length) (by simp)
  rw [List.drop_left] at next
  have width := (h.drop (k := 1) (by simp)).opcode
  have first := (h.drop (k := 3) (by simp)).opcode
  have second := (next.drop (k := 1) (by simp)).opcode
  rw [shortByte fit] at width
  rw [shortByte (show xs.length < 128 by omega)] at first
  rw [shortByte (show ys.length < 128 by omega)] at second
  refine ⟨h.opcode, width, (h.drop (k := 2) (by simp)).opcode, first, next.opcode, second,
    ⟨?_, by omega, ?_⟩, ?_⟩
  · simp [word, signatureBuffer]
    omega
  · intro i hi
    rw [rest.contents i (by simp; omega), List.getElem_append_left hi]
  have last := next.drop (k := 2) (by simp)
  have eq : stop = signatureBuffer + 4 + word xs.length + 2 + word ys.length := by
    apply BitVec.eq_of_toNat_eq
    rw [last.span]
    simp [word, signatureBuffer]
    omega
  rw [← eq]
  exact last

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The bytes reached after compact initialization describe the same
variable-width fields as the shortened signature in the checker. -/
theorem inputs (init : AtCompact a b)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (pair : ShortPair signature.dropLast left right pad skip) (reply : CompactReply b c) :
    Fields c.mem (shortContent left pad) (shortContent right skip) := by
  have len := pair.length
  have fit := pair.fit
  have bound : signature.length ≤ 520 := by rw [List.length_dropLast] at len; omega
  have short := start.shorter
  rw [start.locals.2.1] at short
  obtain ⟨_, _, _, writes, _⟩ := init.resumed reply
  have kept := (h.writesBelow (der.scratch.trans writes.scratch)).shorter bound short
  have bytes : Core.ScriptRange c.mem signatureBuffer
      (signatureBuffer + word signature.dropLast.length) signature.dropLast := by
    refine ⟨?_, by omega, kept.2⟩
    simp [word, signatureBuffer]
    omega
  have lp : (shortContent left pad).length = pad + left.length := by simp [shortContent]
  have rp : (shortContent right skip).length = skip + right.length := by simp [shortContent]
  apply fields (stop := signatureBuffer + word signature.dropLast.length) (by omega)
  rw [lp, rp]
  rw [pair.bytes, shortBody, List.append_assoc, List.append_assoc] at bytes
  rw [pair.bytes, shortBody, List.append_assoc, List.append_assoc]
  exact bytes

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short
