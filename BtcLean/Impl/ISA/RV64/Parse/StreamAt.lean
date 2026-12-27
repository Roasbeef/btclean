import BtcLean.Impl.ISA.RV64.Chain.Since

/-!
  # The byte stream that Core on RV64 parses

  A message from a peer arrives in a `DataStream`. The object of 32 bytes holds
  a vector of bytes and the number of bytes that were read. A read that takes
  the last byte empties the vector and sets the number to zero. The vector
  keeps its block.

  Checked claims:
  * `StreamAt.since`: a stream survives every step that leaves the object and
    the bytes alone.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Chain Wide

/-- The largest message that Core accepts from a peer. -/
def streamLimit : Nat := 4000000

/-- The place of a stream: the object at `a` and its block of `size` bytes at `b`. -/
structure StreamBlock (p : Permissions) (a b : Word) (size : Nat) : Prop where
  /-- The program may use the object. -/
  object : Owned p.readable p.writable 8 (a, 32)
  /-- It may read the block. -/
  data : Shown p.readable 1 (b, size)
  /-- The object is not in the block. -/
  off : Apart (a, 32) (b, size)
  /-- The size of a message is limited. -/
  small : size ≤ streamLimit

/-- The stream at `a` has the bytes `bs` left. -/
structure StreamAt (p : Permissions) (H : Heap (Data p)) (a b : Word) (size : Nat)
    (bs : List UInt8) (m : Memory) : Prop where
  /-- The place. -/
  place : StreamBlock p a b size
  /-- The object is in use. -/
  objectTaken : H.Owned m a 32
  /-- So is the block. -/
  dataTaken : H.Owned m b size
  /-- The number of bytes before the next one, the fields and the bytes. -/
  left : ∃ pos, pos + bs.length ≤ size ∧ readLE m a 8 = b ∧
    readLE m (a + 8#64) 8 = b + BitVec.ofNat 64 (pos + bs.length) ∧
    readLE m (a + 24#64) 8 = BitVec.ofNat 64 pos ∧ Spells (b + BitVec.ofNat 64 pos) bs m

variable {p : Permissions} {H : Heap (Data p)} {m heap : Memory} {a b c : Word} {size n k : Nat}
  {bs : List UInt8} {gone S : List (Word × Nat)}

/-- Bytes survive a copy. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Chain.Spells.copied (h : Spells c bs m)
    (same : Copy m heap a c n) (fit : bs.length ≤ n) : Spells a bs heap := fun i lt =>
  (same i (by omega)).trans (h i lt)

/-- The bytes behind the first ones. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Chain.Spells.drop (h : Spells a bs m) (n : Nat) :
    Spells (a + BitVec.ofNat 64 n) (bs.drop n) m := fun i lt => by
  rw [List.length_drop] at lt
  rw [BitVec.add_assoc, word, ← BitVec.ofNat_add, List.getElem_drop]
  exact h (n + i) (by omega)

/-- The first bytes. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Chain.Spells.take (h : Spells a bs m) (n : Nat) :
    Spells a (bs.take n) m := fun i lt => by
  rw [List.length_take] at lt
  rw [h i (by omega), List.getElem_take]

/-- No bytes are everywhere. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Chain.Spells.nil : Spells a [] m := fun _ lt =>
  absurd lt (Nat.not_lt_zero _)

/-- A stream survives every step that leaves its bytes alone. -/
theorem StreamAt.copied (h : StreamAt p H a b size bs m) (object : Copy m heap a a 32)
    (data : Copy m heap b b size) (one : H.Owned heap a 32) (two : H.Owned heap b size) :
    StreamAt p H a b size bs heap := by
  obtain ⟨pos, fit, first, last, count, bytes⟩ := h.left
  refine ⟨h.place, one, two, pos, fit, by rv_fact, by rv_fact, by rv_fact, ?_⟩
  exact bytes.copied (copy_slice data fit) (le_refl _)

/-- The rest of the stream is not longer than the block. -/
theorem StreamAt.short (h : StreamAt p H a b size bs m) : bs.length ≤ streamLimit := by
  obtain ⟨pos, fit, _⟩ := h.left
  exact Nat.le_trans (by omega) h.place.small

/-- The same for a step that is bounded by a list of ranges. -/
theorem StreamAt.since (h : StreamAt p H a b size bs m) (step : Since H [] S k m heap)
    (one : ∀ q ∈ S, Apart q (a, 32)) (two : ∀ q ∈ S, Apart q (b, size)) :
    StreamAt p H a b size bs heap :=
  h.copied (step.copy h.objectTaken one) (step.copy h.dataTaken two)
    (step.owned h.objectTaken) (step.owned h.dataTaken)

/-- The stream behind the next `n` bytes. The object has the new number of
bytes that were read, or it is empty. -/
theorem StreamBlock.advance {pos k : Nat} (place : StreamBlock p a b size)
    (spells : Spells (b + BitVec.ofNat 64 pos) bs m) (fit : pos + bs.length ≤ size)
    (enough : n ≤ bs.length) (data : Copy m heap b b size) (one : H.Owned heap a 32)
    (two : H.Owned heap b size) (first : readLE heap a 8 = b)
    (last : readLE heap (a + 8#64) 8 = b + BitVec.ofNat 64 (k + (bs.length - n)))
    (next : readLE heap (a + 24#64) 8 = BitVec.ofNat 64 k)
    (now : k = pos + n ∨ k = 0 ∧ bs.length = n) :
    StreamAt p H a b size (bs.drop n) heap := by
  refine ⟨place, one, two, k, ?_, first, by rwa [List.length_drop], next, ?_⟩
  · rw [List.length_drop]
    omega
  · rcases now with rfl | ⟨rfl, all⟩
    · have := (spells.copied (copy_slice data fit) (le_refl _)).drop n
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    · rw [List.drop_eq_nil_of_le (by omega)]
      exact .nil

end BtcLean.Impl.ISA.RV64.Parse
