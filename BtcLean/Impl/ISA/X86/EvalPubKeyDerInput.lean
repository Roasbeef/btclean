import BtcLean.Impl.ISA.Core.SecpPair
import BtcLean.Impl.ISA.X86.EvalPubKeyDerField

/-!
  # The two live short-form DER integers on x86-64

  The parser sees the original signature without its method byte.
  Its byte-level comparisons and both copy sources follow directly
  from the independent two-integer representation.

  Checked claims:
  * Both headers and nonzero leading bytes come from the input.
  * The first and second source ranges hold the original fields.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse (Pair32)

variable {m heap : Memory} {data sp : Word} {body a b : List UInt8}

/-- Every byte at the indicated address equals the corresponding list entry. -/
def FieldAt (m : Memory) (data : Word) (a : List UInt8) : Prop :=
  ∀ j, ∀ hj : j < a.length, m (data + word j) = a[j].toBitVec

/-- Adjacent fields occupy one range in the same order. -/
theorem FieldAt.append :
    FieldAt m data (a ++ b) ↔ FieldAt m data a ∧ FieldAt m (data + word a.length) b := by
  constructor
  · intro h
    constructor
    · intro j hj
      have eq := h j (by simp; omega)
      rw [List.getElem_append_left hj] at eq
      exact eq
    intro j hj
    have eq := h (a.length + j) (by simp [hj])
    rw [List.getElem_append_right (by omega)] at eq
    simpa only [Nat.add_sub_cancel_left, word, BitVec.add_assoc, ← BitVec.ofNat_add] using eq
  rintro ⟨left, right⟩ j hj
  by_cases lt : j < a.length
  · rw [List.getElem_append_left lt]
    exact left j lt
  rw [List.getElem_append_right (by omega)]
  have eq := right (j - a.length) (by rw [List.length_append] at hj; omega)
  simpa only [word, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega :
    a.length ≤ j)] using eq

/-- A nonzero first byte in a nonempty field is nonzero in memory. -/
theorem FieldAt.leading (h : FieldAt m data a) (size : a.length = 32)
    (head : a.head? ≠ some 0) : m data ≠ 0 := by
  cases a with
  | nil => contradiction
  | cons x xs =>
    have byte := h 0 (by simp)
    simp only [word, BitVec.add_zero, List.getElem_cons_zero] at byte
    intro zero
    apply head
    rw [List.head?_cons, Option.some.injEq, ← UInt8.toBitVec_inj]
    exact byte.symm.trans zero

/-- The live reads needed to reach both integer copies. -/
structure PairInput (m : Memory) (data : Word) (a b : List UInt8) : Prop where
  /-- The first four bytes give the sequence and first INTEGER headers. -/
  header : readLE m data 1 = 48 ∧ readLE m (data + 1) 1 = 68 ∧
    readLE m (data + 2) 1 = 2 ∧ readLE m (data + 3) 1 = 32
  /-- The second INTEGER starts after the first 32-byte field. -/
  second : readLE m (data + 36) 1 = 2 ∧ readLE m (data + 37) 1 = 32
  /-- Neither field loses a leading zero. -/
  leading : m (data + 4) ≠ 0 ∧ m (data + 38) ≠ 0
  /-- The first 32-byte source range holds the first integer. -/
  left : FieldAt m (data + 4) a
  /-- The next 32-byte source range holds the second integer. -/
  right : FieldAt m (data + 38) b

/-- The two short-form fields determine all header and source bytes. -/
theorem FieldAt.pair (h : FieldAt m data body) (pair : Pair32 body a b)
    (left : a.head? ≠ some 0) (right : b.head? ≠ some 0) : PairInput m data a b := by
  rw [pair.2.2] at h
  obtain ⟨pre, y⟩ := FieldAt.append.mp h
  obtain ⟨pre, second⟩ := FieldAt.append.mp pre
  obtain ⟨header, x⟩ := FieldAt.append.mp pre
  simp only [List.length_append, pair.1, List.length_cons, List.length_nil] at second y
  change FieldAt m (data + 4) a at x
  change FieldAt m (data + 38) b at y
  refine ⟨?_, ?_, ⟨x.leading pair.1 left, y.leading pair.2.1 right⟩, x, y⟩
  · have first := header 0 (by decide)
    rw [show word 0 = 0#64 by rfl, BitVec.add_zero] at first
    simp only [readByte]
    exact ⟨congrArg (BitVec.zeroExtend 64) first,
      congrArg (BitVec.zeroExtend 64) (header 1 (by decide)),
      congrArg (BitVec.zeroExtend 64) (header 2 (by decide)),
      congrArg (BitVec.zeroExtend 64) (header 3 (by decide))⟩
  have next := second 0 (by decide)
  have last := second 1 (by decide)
  rw [show word 0 = 0#64 by rfl, BitVec.add_zero] at next
  rw [BitVec.add_assoc] at last
  simp only [readByte]
  exact ⟨congrArg (BitVec.zeroExtend 64) next, congrArg (BitVec.zeroExtend 64) last⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
