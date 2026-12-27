import BtcLean.Impl.ISA.RV64.Chain.Constant
import BtcLean.Impl.ISA.RV64.Chain.Since

/-!
  # Text objects of Core on RV64

  A `std::string` has 32 bytes: a pointer to the text, the length, and 16
  bytes that hold either a short text or the capacity of a block on the
  heap. The reason of a rejection is such an object. Validation never reads
  the text, so the predicate says nothing about it.

  Checked claims:
  * `TextPlace.own`, `TextPlace.gap`: the program may write the text, and the
    text is apart from the stack.
  * `TextPlace.finish`: storing the text and the length completes the string.
  * `StringAt.since`: a string survives steps that leave the object alone.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {m mid heap : Memory} {a d : Word} {n c al : Nat}
  {bs S : List (Word × Nat)} {s : Word × Nat}

/-- The text of the string at `a` has its place at `d`, with room for `n` bytes
and a zero byte. The place is inside the object, or it is the block `bs` on the
heap. -/
def TextPlace (p : Permissions) (H : Heap (Data p)) (a : Word) (n : Nat) (d : Word)
    (bs : List (Word × Nat)) (m : Memory) : Prop :=
  (bs = [] ∧ n ≤ 15 ∧ d = a + 16#64) ∨ ∃ cap, bs = [(d, cap + 1)] ∧ n ≤ cap ∧
    cap + 1 ≤ largeLimit ∧ readLE m (a + 16#64) 8 = BitVec.ofNat 64 cap ∧ d ≠ 0#64 ∧
    Owned p.readable p.writable 1 (d, cap + 1) ∧ H.block m d (cap + 1) ∧
    Apart (d, cap + 1) (a, 32)

/-- A string of `n` bytes at `a`. The list `bs` has the block on the heap, if
there is one. -/
structure StringAt (p : Permissions) (H : Heap (Data p)) (a : Word) (n : Nat)
    (bs : List (Word × Nat)) (m : Memory) : Prop where
  /-- The length. -/
  size : readLE m (a + 8#64) 8 = BitVec.ofNat 64 n
  /-- The place of the text. -/
  place : ∃ d, readLE m a 8 = d ∧ TextPlace p H a n d bs m

/-- The program may write the text. -/
theorem TextPlace.own (h : TextPlace p H a n d bs m)
    (object : Owned p.readable p.writable 8 (a, 32)) :
    Owned p.readable p.writable 1 (d, n + 1) := by
  rcases h with ⟨_, short, rfl⟩ | ⟨cap, _, fit, _, _, _, own, _⟩
  · exact owned_slice object (o := 16) (by omega)
  · have := owned_slice own (o := 0) (k := n + 1) (by omega)
    rwa [BitVec.add_zero] at this

/-- The text is in use. -/
theorem TextPlace.taken (h : TextPlace p H a n d bs m) (mine : H.Owned m a 32) :
    H.Owned m d (n + 1) := by
  rcases h with ⟨_, short, rfl⟩ | ⟨cap, _, fit, _, _, _, _, live, _⟩
  · exact mine.field 16 (n + 1) (by omega)
  · exact (Heap.block_owned live).head _ (by omega)

/-- The text is apart from a range that was in use at the start. -/
theorem TextPlace.gap (h : TextPlace p H a n d bs mid) (new : ∀ b ∈ bs, Unused H m b)
    (own : H.Owned m s.1 s.2) (gap : Apart s (a, 32)) : Apart s (d, n + 1) := by
  rcases h with ⟨_, short, rfl⟩ | ⟨cap, rfl, fit, _⟩
  · exact gap.mono_right (part_slice (o := 16) (by omega))
  · exact ((new _ (.head _)).apart own).symm.mono_right (.head (by omega))

/-- The text is behind the pointer and the length. -/
theorem TextPlace.behind (h : TextPlace p H a n d bs m) : Apart (d, n + 1) (a, 16) := by
  rcases h with ⟨_, short, rfl⟩ | ⟨cap, _, fit, _, _, _, _, _, off⟩
  · have := slice_apart (a := a) (o := 0) (k := 16) (q := 16) (j := n + 1) (by omega) (by omega)
    rwa [BitVec.add_zero] at this
  · exact (off.mono (.head (by omega))).mono_right (.head (by omega))

/-- Storing the text and the length completes the string. -/
theorem TextPlace.finish (h : TextPlace p H a n d bs mid)
    (step : Since H [] [(a, 32), s] c m mid) (ptr : readLE mid a 8 = d)
    (new : ∀ b ∈ bs, Unused H m b) (mine : H.Owned mid a 32) (stack : H.Owned mid s.1 s.2)
    (gap : Apart s (a, 32)) (stores : Changes [(a + 8#64, 8), (d, n + 1), s] mid heap)
    (size : readLE heap (a + 8#64) 8 = BitVec.ofNat 64 n) :
    Since H [] [(a, 32), s] c m heap ∧ StringAt p H a n bs heap := by
  have own : ∀ q ∈ [(a + 8#64, 8), (d, n + 1), s], H.Owned mid q.1 q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨mine.field 8 8 (by decide), h.taken mine, stack⟩
  have behind := h.behind
  have first : Copy mid heap a a 8 := changes_copy stores (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by region, behind.mono_right (by region), gap.mono_right (by region)⟩)
  obtain ⟨_, block, _⟩ := Heap.same stores own
  refine ⟨(step.trans (Since.changes stores own) (by simp) ?_).less (by omega), size, d, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left]
    refine ⟨.inl (.inl (by region)), ?_, .inl (.inr .refl)⟩
    rcases h with ⟨_, short, rfl⟩ | ⟨cap, rfl, fit, _⟩
    · exact .inl (.inl (part_slice (o := 16) (by omega)))
    · exact .inr fun x hit => new _ (.head _) x (Part.head (by omega) x hit)
  · rw [← ptr]
    rv_fact
  · rcases h with ⟨none, short, at_⟩ | ⟨cap, one, fit, small, room, nonzero, mine, live, off⟩
    · exact .inl ⟨none, short, at_⟩
    · have full : Copy mid heap (a + 16#64) (a + 16#64) 8 := changes_copy stores (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨by region, (off.mono (.head (by omega))).mono_right (by region),
          gap.mono_right (by region)⟩)
      exact .inr ⟨cap, one, fit, small, by rv_fact, nonzero, mine, block ▸ live, off⟩

/-- A string survives a step that leaves the object alone. -/
theorem StringAt.since (h : StringAt p H a n bs m) (step : Since H [] S c m heap)
    (own : H.Owned m a 32) (gap : ∀ q ∈ S, Apart q (a, 32)) : StringAt p H a n bs heap := by
  obtain ⟨size, d, ptr, place⟩ := h
  have copy := step.copy own gap
  refine ⟨by rv_fact, d, by rv_fact, ?_⟩
  rcases place with short | ⟨cap, eq, fit, small, room, nonzero, mine, live, off⟩
  · exact .inl short
  · exact .inr ⟨cap, eq, fit, small, by rv_fact, nonzero, mine,
      step.blocks d _ (by omega) nonzero live (by simp), off⟩

/-- The block of a string is in use and not empty. -/
theorem StringAt.used (h : StringAt p H a n bs m) :
    ∀ q ∈ bs, 0 < q.2 ∧ H.Owned m q.1 q.2 := by
  obtain ⟨_, d, _, ⟨rfl, _⟩ | ⟨cap, rfl, _, _, _, _, _, live, _⟩⟩ := h
  · simp
  · simpa using Heap.block_owned live

/-- A text on the heap is not inside the object. -/
theorem heap_outside {cap : Nat} (off : Apart (d, cap + 1) (a, 32)) : d ≠ a + 16#64 := by
  rintro rfl
  refine off (a + 16#64) ?_ ?_
  · rw [Hits, BitVec.sub_self]
    exact Nat.succ_pos _
  · rw [Hits, BitVec.add_comm, BitVec.add_sub_cancel]
    change 16 < 32
    decide

end BtcLean.Impl.ISA.RV64.Chain
