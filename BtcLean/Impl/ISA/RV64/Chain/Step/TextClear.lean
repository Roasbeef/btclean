import BtcLean.Impl.ISA.RV64.Chain.Step.StringMove

/-!
  # Clearing a text of Core on RV64

  Checked claims:
  * `leads_textClear`: the assignment of an empty string to a text on the heap or in the object
    leaves an empty text with the same block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell : Word} {m : Memory}
  {r : Nat → Word} {n : Nat} {bs : List (Word × Nat)}

/-- The ranges that the assignment may change: both objects, the stack and the text. -/
abbrev clearRanges (r : Nat → Word) (bs : List (Word × Nat)) : List (Word × Nat) :=
  (r 10, 32) :: (r 11, 32) :: (r 2 - 48#64, 48) :: bs

/-- The assignment of the empty string at A1 clears the text at A0. -/
theorem leads_textClear (host : Host p lib cell m) (code : Linked p CoreActiveRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 48#64, 48))
    (object : Owned p.readable p.writable 8 (r 10, 32))
    (source : Owned p.readable p.writable 8 (r 11, 32))
    (taken : ∀ q ∈ [(r 10, 32), (r 11, 32), (r 2 - 48#64, 48)], H.Owned m q.1 q.2)
    (one : Apart (r 2 - 48#64, 48) (r 10, 32)) (two : Apart (r 2 - 48#64, 48) (r 11, 32))
    (off : Apart (r 10, 32) (r 11, 32)) (empty : readLE m (r 11) 8 = r 11 + 16#64)
    (none : readLE m (r 11 + 8#64) 8 = 0#64) (text : StringAt p H (r 10) n bs m)
    (blocks : ∀ q ∈ bs, Apart (r 2 - 48#64, 48) q ∧ Apart q (r 11, 32)) :
    Leads p lib ⟨coreRV64StringMoveBase, r, m⟩
      (Handed H ⟨coreRV64StringMoveBase, r, m⟩ (clearRanges r bs) fun _ fin =>
        Since H [] (clearRanges r bs) 0 m fin ∧ StringAt p H (r 10) 0 bs fin ∧
          readLE fin (r 11) 8 = r 11 + 16#64 ∧ readLE fin (r 11 + 8#64) 8 = 0#64) := by
  obtain ⟨size, d, ptr, place⟩ := text
  have own := place.own object
  have behind := place.behind
  have all : ∀ q ∈ clearRanges r bs, H.Owned m q.1 q.2 := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      at taken
    simp only [clearRanges, List.forall_mem_cons]
    exact ⟨taken.1, taken.2.1, taken.2.2,
      fun q mem => ((StringAt.mk size ⟨d, ptr, place⟩ : StringAt p H (r 10) n bs m).used q mem).2⟩
  have byte : Part (d, 1) (d, n + 1) := .head (by omega)
  have inside : Part (d, 1) (r 10, 32) ∨ ∃ q ∈ bs, Part (d, 1) q := by
    rcases place with ⟨_, short, rfl⟩ | ⟨cap, rfl, _⟩
    · exact .inl (by region)
    · exact .inr ⟨_, .head _, .head (by omega)⟩
  have first : Owned p.readable p.writable 1 (d, 1) := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      owned_slice own (o := 0) (k := 1) (by omega)
  have gap : Apart (r 2 - 48#64, 48) (d, 1) := inside.elim (fun part => one.mono_right part)
    fun ⟨q, mem, part⟩ => (blocks q mem).1.mono_right part
  have gap' : Apart (d, 1) (r 11, 32) := inside.elim (fun part => off.mono part)
    fun ⟨q, mem, part⟩ => (blocks q mem).2.mono part
  refine (leads_stringClear host code link stack object source one two off empty none ptr
    first gap (behind.mono byte) gap').mono ?_
  rintro ⟨_, q, fin⟩ ⟨back, step, done, done'⟩
  dsimp only at step done done'
  have wide : Changes (clearRanges r bs) m fin := step.parts (by
    simp only [clearRanges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    refine ⟨⟨_, .head _, by region⟩, ?_, ⟨_, .tail _ (.head _), by region⟩,
      ⟨_, .tail _ (.tail _ (.head _)), .refl⟩⟩
    exact inside.elim (fun part => ⟨_, .head _, part⟩) fun ⟨q, mem, part⟩ =>
      ⟨q, .tail _ (.tail _ (.tail _ mem)), part⟩)
  obtain ⟨_, block, _⟩ := Heap.same wide all
  have start : Copy m fin (r 10) (r 10) 8 := changes_copy step (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, (behind.mono byte).mono_right (by region), by region, by region⟩)
  have source' : Copy m fin (r 11) (r 11) 8 := changes_copy step (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, gap'.mono_right (by region), by region, by region⟩)
  refine ⟨back, .changes wide all, .changes wide all, ⟨done, d, by rv_fact, ?_⟩, by rv_fact, done'⟩
  rcases place with ⟨rfl, _, at_⟩ | ⟨cap, rfl, fit, small, room, nonzero, mine, live, apart⟩
  · exact .inl ⟨rfl, Nat.zero_le _, at_⟩
  · have edge : Copy m fin (r 10 + 16#64) (r 10 + 16#64) 8 := changes_copy step (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨by region, (apart.mono (.head (by omega))).mono_right (by region), by region,
        by region⟩)
    exact .inr ⟨cap, rfl, Nat.zero_le _, small, by rv_fact, nonzero, mine, block ▸ live, apart⟩

end BtcLean.Impl.ISA.RV64.Chain
