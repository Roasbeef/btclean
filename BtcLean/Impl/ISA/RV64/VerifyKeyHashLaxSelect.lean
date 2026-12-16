import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxSource

/-!
  # The two RV64 scalar decisions

  Checked claims:
  * The measured payload selects the copy or overflow branch after all leading zeros.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 2048

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

open Core.SecpParse (shortContent compactField)
open BtcLean.Impl.ISA.TokenizerImages
open Short (Args)
variable {old : Nat → Word} {upper : Bool} {ptr stop : Word}

/-- Padding removal uses the measured count, and the original payload
determines the actual copy arguments or the overflow branch. -/
theorem Source.select (src : Source m ptr xs k) (image : Linked m)
    (atByte : Cursor upper r old q ptr (k + xs.length)) (head : xs.head? ≠ some 0) :
    CheckedArrives permissions ⟨scalarSite upper (k + xs.length), q, m⟩
      (Decision upper r old m (ptr + word k) xs.length) := by
  obtain ⟨u, path, next⟩ := scan image atByte src.limit src.bytes src.lo src.hi
  suffices h : CheckedArrives permissions ⟨scalarSite upper xs.length, u, m⟩
      (Decision upper r old m (ptr + word k) xs.length) by
    obtain ⟨v, more, result⟩ := h
    exact ⟨v, path.trans more, result⟩
  by_cases pos : 0 < xs.length
  · have bounds := src.span
    have len := src.limit
    have acc := pairAccess (addr := ptr + word k) (by omega)
    have first := Short.nonzeroHead (Short.payload src.bytes) pos head
    cases upper
    · exact lowerNonzero image next pos (by omega) acc first
    exact upperNonzero image next pos (by omega) acc first
  have eq : xs.length = 0 := by omega
  rw [eq] at next ⊢
  exact emptyCall image next

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
