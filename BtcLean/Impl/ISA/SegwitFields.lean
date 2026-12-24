import BtcLean.Impl.ISA.GoHeap

/-!
  # The known fields of a Go frame

  A routine relies on the words that it saved in its frame. The proofs list
  these words with their offsets, widths and values.

  Checked claims:
  * A field that was just stored joins the list.
-/

namespace BtcLean.Impl.ISA.Segwit

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Fields of the frame, each with its offset, its width and its value. -/
abbrev Fields := List (Nat × Nat × Word)

/-- The frame holds these fields. -/
def Holds (m : Memory) (sp : Word) (l : Fields) : Prop :=
  ∀ q ∈ l, readLE m (sp + word q.1) q.2.1 = q.2.2

/-- The fields avoid the ranges at these offsets, and all of them end below
`top`. The frame of the RV64 serializer has 224 bytes. -/
def Avoid (l : Fields) (rs : List (Nat × Nat)) (top : Nat := 224) : Prop :=
  ∀ q ∈ l, q.1 + q.2.1 ≤ top ∧ ∀ r ∈ rs, r.1 + r.2 ≤ top ∧ (r.1 + r.2 ≤ q.1 ∨ q.1 + q.2.1 ≤ r.1)

instance instDecidableAvoid (l : Fields) (rs : List (Nat × Nat)) (top : Nat) :
    Decidable (Avoid l rs top) :=
  inferInstanceAs (Decidable (∀ q ∈ l, _ ∧ ∀ r ∈ rs, _ ∧ _))

variable {m : Memory} {sp : Word} {l : Fields}

/-- A field that was just stored joins the list. -/
theorem Holds.cons {q : Nat × Nat × Word} (h : Holds m sp l)
    (new : readLE m (sp + word q.1) q.2.1 = q.2.2) : Holds m sp (q :: l) := by
  intro r mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact new
  exact h r mem

/-- A listed field is a known field. -/
macro (name := fieldMem) "field_mem" : tactic =>
  `(tactic| repeat first | exact List.Mem.head _ | apply List.Mem.tail)

end BtcLean.Impl.ISA.Segwit
