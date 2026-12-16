import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictTransfer
import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortFields

/-!
  # Strict DER fields in the RV64 parser frame

  The original shortened signature survives the public-key and
  zero-initialization calls. Strict DER supplies the measured bytes
  and both short lengths, even when a value is out of range.

  Checked claims:
  * The parser reads the complete two payloads in their original order.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict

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

open Core.SecpParse (StrictFields StrictPart keptDigits)
open Short (Args Moved EmptySlot Cursor site payload nonzeroHead)

open Short (Fields)
open private Short.fields from BtcLean.Impl.ISA.RV64.VerifyKeyHashShortFields

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The bytes reached after compact initialization describe the same
strict fields as the shortened signature in the checker. -/
theorem inputs (init : AtCompact a b)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (pair : StrictFields signature.dropLast left right pad skip) (reply : CompactReply b c) :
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
  apply Short.fields (stop := signatureBuffer + word signature.dropLast.length) (by omega)
  rw [lp, rp]
  rw [pair.bytes, shortBody, List.append_assoc, List.append_assoc] at bytes
  rw [pair.bytes, shortBody, List.append_assoc, List.append_assoc]
  exact bytes

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
