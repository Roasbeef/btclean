import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictTransfer

/-!
  # The measured RV64 compact slots include zero

  Both copies preserve the saved words and return link.
  The initialized bytes supply the entire field when the scan
  consumes every byte.

  Checked claims:
  * The first copy preserves the second source and its empty slot.
  * Both fields occupy the exact 64 bytes passed to the parser.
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

variable {upper : Bool} {n : Nat}

/-- A zero slot contains precisely the compact representation of zero. -/
theorem emptyRange (empty : EmptySlot upper m) :
    Core.ScriptRange m (scalarTarget upper) (scalarTarget upper + 32) (compactField []) := by
  refine ⟨by cases upper <;> decide, by decide, ?_⟩
  intro i hi
  change i < (List.replicate 32 (0 : UInt8)).length at hi
  rw [empty i (by simpa using hi)]
  change _ = (List.replicate 32 (0 : UInt8))[i].toBitVec
  rw [List.getElem_replicate]
  rfl

/-- Either count returns to the selected link, preserves the saved
frame and leaves all changes within the current DER scratch. -/
theorem Transfer.after (copy : Transfer upper ptr n s t) (saved : DerSaved r s.mem) :
    t.pc = scalarLink upper ∧ ParserKept s.regs t.regs ∧ DerSaved r t.mem ∧
      DerWrites s.mem t.mem := by
  cases copy with
  | positive h => exact ⟨h.pc, h.kept, h.saved saved, h.frame⟩
  | empty _ _ _ pc kept same =>
    rw [same]
    exact ⟨pc, kept, saved, fun _ _ _ _ => rfl⟩

/-- The first copy produces the lower compact field while preserving
the upper zeros and the entire second source, even at count zero. -/
theorem Transfer.lower {src stop last : Word}
    (copy : Transfer false ptr left.length s t)
    (lower : EmptySlot false s.mem) (upper : EmptySlot true s.mem)
    (raw : Core.ScriptRange s.mem ptr stop left)
    (tail : Core.ScriptRange s.mem src last right) (lo : 0x4000000 ≤ src.toNat) :
    Core.ScriptRange t.mem derInput (derInput + 32) (compactField left) ∧
    EmptySlot true t.mem ∧ Core.ScriptRange t.mem src last right := by
  cases copy with
  | positive h => exact ⟨h.field lower raw, h.upperEmpty upper, h.source tail lo⟩
  | empty width _ _ _ _ same =>
    rw [same, List.length_eq_zero_iff.mp width]
    exact ⟨emptyRange lower, upper, tail⟩

/-- Two adjacent compact slots give one measured input to the parser. -/
theorem joinFields
    (lower : Core.ScriptRange m derInput (derInput + 32) (compactField left))
    (upper : Core.ScriptRange m (derInput + 32) (derInput + 64) (compactField right))
    (lo : left.length ≤ 32) (hi : right.length ≤ 32) :
    Core.ScriptRange m derInput (derInput + 64) (compactField left ++ compactField right) := by
  have width := Core.SecpParse.compactField_length lo
  have total : (compactField left ++ compactField right).length = 64 := by
    rw [List.length_append, width, Core.SecpParse.compactField_length hi]
  refine ⟨by rw [total]; rfl, by omega, ?_⟩
  intro i bound
  by_cases small : i < (compactField left).length
  · rw [List.getElem_append_left small]
    exact lower.contents i small
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt small)
  have lt : j < (compactField right).length := by simpa using bound
  rw [show word ((compactField left).length + j) = 32 + word j by
    rw [width, word, BitVec.ofNat_add]
    rfl, ← BitVec.add_assoc, List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  exact upper.contents j lt

/-- The second copy finishes the measured compact request, including
the case where its significant count is zero. -/
theorem Transfer.both {stop : Word} (copy : Transfer true ptr right.length s t)
    (empty : EmptySlot true s.mem) (input : Core.ScriptRange s.mem ptr stop right)
    (lower : Core.ScriptRange s.mem derInput (derInput + 32) (compactField left))
    (size : left.length ≤ 32) :
    Core.ScriptRange t.mem derInput (derInput + 64) (compactField left ++ compactField right) := by
  cases copy with
  | positive h => exact h.both empty input lower size
  | empty width _ _ _ _ same =>
    rw [same, List.length_eq_zero_iff.mp width]
    exact joinFields lower (emptyRange empty) size (by decide)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
