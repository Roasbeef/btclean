import BtcLean.Impl.ISA.RV64.NumberCode

/-!
  # The frame of a numeric opcode on RV64

  A numeric opcode keeps its return link, the stack and the popped numbers in
  its frame. This module states what the frame holds after some pops.

  Checked claims:
  * The next number extends the frame, and a callee does not overwrite it.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Tokenizer (word)

variable {G : Ground} {link : Word} {n : Nat} {got : List Int} {l : List (Nat × Word)}

/-- The known words of the frame after some pops: the return link, the stack
and the numbers. -/
structure Kept (G : Ground) (n : Nat) (link : Word) (got : List Int) (l : List (Nat × Word)) :
    Prop where
  /-- The return link. -/
  link : l.lookup 0 = some link
  /-- The stack. -/
  self : l.lookup (16 + 8 * n) = some (G.vm + 288)
  /-- The numbers. -/
  numbers : ∀ i < got.length, l.lookup (numberSlot n i) = some (BitVec.ofInt 64 got[i]!)
  /-- There is nothing below the last number. -/
  free : ∀ r ∈ l, r.1 + 8 ≤ 24 + 8 * n ∧ (r.1 = 0 ∨ numberSlot n got.length + 8 ≤ r.1)

/-- One more number in the frame. -/
theorem Kept.next {v : Int} (h : Kept G n link got l) (more : got.length + 1 < n) :
    Kept G n link (got ++ [v]) ((numberSlot n got.length, BitVec.ofInt 64 v) :: l) := by
  have skip {o : Nat} (ne : o ≠ numberSlot n got.length) :
      ((numberSlot n got.length, BitVec.ofInt 64 v) :: l).lookup o = l.lookup o := by
    rw [List.lookup_cons, beq_eq_false_iff_ne.mpr ne]
  refine ⟨(skip ?_).trans h.link, (skip ?_).trans h.self, fun i lt => ?_, fun r mem => ?_⟩
  · unfold numberSlot; omega
  · unfold numberSlot; omega
  · rw [List.length_append, List.length_singleton] at lt
    by_cases old : i < got.length
    · rw [skip (by unfold numberSlot; omega), h.numbers i old]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left old]
    obtain rfl : i = got.length := by omega
    simp
  rw [List.length_append, List.length_singleton]
  rcases List.mem_cons.mp mem with rfl | mem
  · dsimp only [numberSlot]
    omega
  have := h.free r mem
  unfold numberSlot at this ⊢
  omega

/-- The frame during the pops. A callee uses at most two argument slots. -/
theorem Kept.avoid {w : Nat} (h : Kept G n link got l) (more : got.length < n) (le : w ≤ 16) :
    Avoids l 8 w (24 + 8 * n + 48) = true := by
  rw [Avoids, List.all_eq_true]
  intro r mem
  have := h.free r mem
  unfold numberSlot at this
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]
  omega

end BtcLean.Impl.ISA.RV64
