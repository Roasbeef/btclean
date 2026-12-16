import BtcLean.Impl.ISA.X86.EvalPubKeyLaxLengthParsed
import BtcLean.Impl.ISA.Core.SecpLaxFields

/-!
  # Measured suffixes of a lax signature

  Use one bounded input throughout the length, tag and payload
  transitions. Each position is an offset into this original slice.

  Checked claims:
  * An admitted payload and its unconsumed suffix occupy adjacent
    measured intervals, including when either is empty.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (natOfBytes)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base fs data : Word} {first : Bool} {a b body : List UInt8}
  {off total z : Nat}

/-- A suffix of the original shortened signature starts at the
measured offset and continues to the original end. -/
structure LaxSuffix (m : Memory) (data : Word) (total off : Nat) (a : List UInt8) : Prop where
  /-- The shortened operand is bounded by the original push limit. -/
  bound : total ≤ 520
  /-- This suffix accounts for the entire remaining range. -/
  size : off + a.length = total
  /-- Every byte is in the original allocation. -/
  field : FieldAt m (data + word off) a

variable {k : Nat} {byte : UInt8} {t : State} {q : Nat → Word}

/-- Consuming a prefix preserves the rest at the advanced offset. -/
theorem LaxSuffix.split (h : LaxSuffix m data total off a) (fit : k ≤ a.length) :
    FieldAt m (data + word off) (a.take k) ∧
    LaxSuffix m data total (off + k) (a.drop k) := by
  have eq := h.field
  rw [← List.take_append_drop k a, FieldAt.append, List.length_take_of_le fit] at eq
  refine ⟨eq.1, h.bound, ?_, ?_⟩
  · rw [List.length_drop, ← h.size]
    omega
  rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]
  exact eq.2

/-- Advancing by one byte preserves the measured suffix. -/
theorem LaxSuffix.next (h : LaxSuffix m data total off (byte :: a)) :
    LaxSuffix m data total (off + 1) a :=
  (h.split (k := 1) (by simp)).2

/-- A nonempty suffix guarantees one permitted read at its cursor. -/
theorem LaxSuffix.access (h : LaxSuffix m data total off (byte :: a))
    (read : UserSpan p.readable data total) :
    UserSpan p.readable (data + word off) 1 :=
  read.field off 1 (by rw [← h.size, List.length_cons]; omega)

/-- The first byte lies strictly before the original end. -/
theorem LaxSuffix.more (h : LaxSuffix m data total off (byte :: a)) :
    ¬(word off == word total) = true := by
  intro eq
  have := congrArg BitVec.toNat (beq_iff_eq.mp eq)
  have n := h.size
  rw [List.length_cons] at n
  have bound := h.bound
  simp [word] at this
  omega

/-- An INTEGER parse either reaches the zero-result epilogue or
identifies both the payload and the untouched suffix at their measured offsets. -/
def IntegerAt (first : Bool) (base data : Word) (r : Nat → Word) (m : Memory)
    (total : Nat) (parsed : Option (List UInt8 × List UInt8)) (t : State) : Prop :=
  match parsed with
  | none => LaxFailure base r t
  | some (content, rest) =>
    ∃ pos, ContentAt first base r pos content.length t ∧
      FieldAt m (data + word pos) content ∧ LaxSuffix m data total (pos + content.length) rest

/-- The same INTEGER result holds through the preceding header checks. -/
theorem IntegerAt.before {parsed : Option (List UInt8 × List UInt8)}
    (h : IntegerAt first base data q m total parsed t) (pre : LengthSaved first r q) :
    IntegerAt first base data r m total parsed t := by
  cases parsed with
  | none => exact LaxFailure.before h pre.caller
  | some pair =>
    obtain ⟨a, b⟩ := pair
    obtain ⟨pos, placed, field, rest⟩ := h
    exact ⟨pos, placed.before pre, field, rest⟩

/-- A successful length comparison selects exactly the corresponding
prefix and suffix. Failure reads no bytes of the incomplete payload. -/
theorem LaxSuffix.result {n : Nat} (h : LaxSuffix m data total off a)
    (step : if off + n ≤ total then ContentAt first base r off n t else LaxFailure base r t) :
    IntegerAt first base data r m total
      (if n ≤ a.length then some (a.take n, a.drop n) else none) t := by
  have nbytes := h.size
  by_cases fits : n ≤ a.length
  · rw [ite_eq_left fits]
    rw [ite_eq_left (by omega)] at step
    obtain ⟨bytes, after⟩ := h.split fits
    refine ⟨off, ?_, bytes, ?_⟩ <;> rwa [List.length_take_of_le fits]
  rw [ite_eq_right fits]
  rw [ite_eq_right (by omega)] at step
  exact step

end BtcLean.Impl.ISA.X86.Eval.PubKey
