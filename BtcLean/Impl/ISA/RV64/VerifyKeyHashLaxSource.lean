import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxWidthTest
import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortPadding

/-!
  # Isolating the original INTEGER payload on RV64

  Checked claims:
  * Each checked suffix determines the whole payload and the exact source of its digits.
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

/-- A scalar has a bounded extent in the original signature region,
from its actual starting pointer through the declared length. -/
structure Source (m : Memory) (ptr : Word) (xs : List UInt8) (pad : Nat) : Prop where
  /-- The complete width is bounded by the initial push. -/
  limit : pad + xs.length ≤ 520
  /-- The original pointer is above the parser's scratch space. -/
  lo : 0x4000000 ≤ ptr.toNat
  /-- The full payload remains in the readable upper interval. -/
  hi : (ptr + word (pad + xs.length)).toNat ≤ 0x90000000
  /-- The declared contents include all discarded leading zeros. -/
  bytes : Core.ScriptRange m ptr (ptr + word (pad + xs.length)) (shortContent xs pad)

/-- Extract the original INTEGER payload from its measured suffix, ignoring the tail. -/
theorem Input.source (h : Input m n i (shortContent xs k ++ ys)) :
    Source m (signatureBuffer + word i) xs k := by
  have size : (shortContent xs k).length = k + xs.length := by simp [shortContent]
  have eq := h.whole
  rw [List.length_append, size] at eq
  have lt := h.bound
  constructor
  · omega
  · simp [signatureBuffer, word]
    omega
  · simp [signatureBuffer, word]
    omega
  refine ⟨?_, by rw [size]; omega, ?_⟩
  · rw [size]
    simp [signatureBuffer, word]
    omega
  intro j hj
  have b := h.bytes.contents j (by rw [List.length_append]; omega)
  rw [List.getElem_append_left hj] at b
  exact b

/-- The significant suffix fits the copy service's source interval,
also when the field contains no significant byte. -/
theorem Source.span (src : Source m ptr xs k) :
    0x4000000 ≤ (ptr + word k).toNat ∧
      (ptr + word k).toNat + xs.length ≤ 0x90000000 := by
  have lo := src.lo
  have hi := src.hi
  have total := src.bytes.span
  rw [shortContent, List.length_append, List.length_replicate] at total
  have suffix := (Short.payload src.bytes).span
  omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
