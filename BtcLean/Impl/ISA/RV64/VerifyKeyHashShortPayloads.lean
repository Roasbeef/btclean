import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortPadding

/-!
  # Both RV64 compact integers in one buffer

  The left copy preserves the right source. The right copy preserves
  the completed left slot. The two disjoint slots then form the
  single input of the compact parser.

  Checked claims:
  * Both copies preserve the saved registers, guard and all surrounding reads.
  * The final 64 bytes are the two compact integers in their original order.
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


variable {upper : Bool} {n : Nat}

/-- Each variable-width copy is confined to its own half of the temporary. -/
theorem Moved.frame (copy : Moved upper ptr n s t) : DerWrites s.mem t.mem := by
  intro p count gap _
  apply copy.slot
  cases upper
  · exact gap.storeField 824 32 (by decide)
  exact gap.storeField 856 32 (by decide)

/-- All saved registers and the stack guard survive a copy into either slot. -/
theorem Moved.saved (copy : Moved upper ptr n s t) (saved : DerSaved r s.mem) :
    DerSaved r t.mem := by
  have keep : ∀ p count, DisjointRead (scalarTarget upper) 32 p count →
      readLE t.mem p count = readLE s.mem p count := copy.slot
  cases upper <;> simpa (disch := exact away (by decide)) only [DerSaved, keep] using saved

/-- Copying the left field leaves the whole input of the right scan
unchanged, including its original leading zeros. -/
theorem Moved.source {src stop : Word} (copy : Moved false ptr n s t)
    (range : Core.ScriptRange s.mem src stop body) (low : 0x4000000 ≤ src.toNat) :
    Core.ScriptRange t.mem src stop body := by
  have span := range.span
  have bound := stop.isLt
  have top : (scalarTarget false).toNat + 32 ≤ 0x8000 := by decide
  exact range.after fun _ hi => copy.slot.byte (n := body.length) (away (by omega)) hi

/-- The right copy preserves the first slot and fills the second.
The resulting 64-byte range contains the two exact compact integers. -/
theorem Moved.both {stop : Word} (copy : Moved true ptr right.length s t)
    (empty : EmptySlot true s.mem) (input : Core.ScriptRange s.mem ptr stop right)
    (lower : Core.ScriptRange s.mem derInput (derInput + 32) (compactField left))
    (size : left.length ≤ 32) :
    Core.ScriptRange t.mem derInput (derInput + 64) (compactField left ++ compactField right) := by
  have upper := copy.field empty input
  have width := Core.SecpParse.compactField_length size
  have total : (compactField left ++ compactField right).length = 64 := by
    rw [List.length_append, width, Core.SecpParse.compactField_length copy.size.2]
  refine ⟨by rw [total]; rfl, by omega, ?_⟩
  intro i hi
  by_cases lo : i < (compactField left).length
  · rw [copy.slot.byte (n := 32) (away (by decide)) (by omega : i < 32), lower.contents i lo,
      List.getElem_append_left lo]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lo)
  have lt : j < (compactField right).length := by simpa using hi
  rw [show word ((compactField left).length + j) = 32 + word j by
    rw [width, word, BitVec.ofNat_add]
    rfl, ← BitVec.add_assoc, List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  exact upper.contents j lt

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short
