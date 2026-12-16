import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortZeroes

/-!
  # Readback of a right-aligned RV64 compact field

  The checked copy ends at the boundary of the selected slot.
  The untouched prefix comes from the compact initialization.

  Checked claims:
  * The significant suffix is the original source without the leading zeros.
  * The prefix and the suffix form the exact 32-byte compact integer.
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


/-- Skipping the measured zeros in the source exposes the original
significant bytes at the pointer that the loop supplies to memcpy. -/
theorem payload {stop : Word} (range : Core.ScriptRange m ptr stop (shortContent body pad)) :
    Core.ScriptRange m (ptr + word pad) stop body := by
  have bound : pad ≤ (shortContent body pad).length := by simp [shortContent]
  have after := range.drop bound
  rw [shortContent, List.drop_left' (List.length_replicate ..)] at after
  exact after

/-- A measured copy into an initially zero slot yields the exact
compact representation, including every untouched leading byte. -/
theorem Moved.field {upper : Bool} {stop : Word}
    (copy : Moved upper ptr body.length s t)
    (empty : EmptySlot upper s.mem) (source : Core.ScriptRange s.mem ptr stop body) :
    Core.ScriptRange t.mem (scalarTarget upper) (scalarTarget upper + 32) (compactField body) := by
  let header := List.replicate (32 - body.length) (0 : UInt8)
  have len : header.length = 32 - body.length := List.length_replicate
  have total : (header ++ body).length = 32 := Core.SecpParse.compactField_length copy.size.2
  have fits : (scalarTarget upper).toNat + 32 < 2 ^ 64 := by cases upper <;> decide
  have zero : Core.ScriptRange s.mem (scalarTarget upper)
      (scalarTarget upper + word header.length) header := by
    refine ⟨?_, by omega, ?_⟩
    · rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    intro i hi
    rw [empty i (by omega)]
    exact (congrArg UInt8.toBitVec (List.getElem_replicate hi)).symm
  have placed : Core.Copy.Prefix s.mem t.mem ptr
      (scalarTarget upper + word header.length) body.length body.length := by
    rw [len]
    exact copy.copied
  have result := placed.appendRange zero source (by omega) (by omega)
  rw [total] at result
  exact result

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short
