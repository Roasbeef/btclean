import BtcLean.Impl.ISA.X86.Chain.Step.StringMove

/-!
  # Clearing a text of Core on x86-64

  Checked claims:
  * `leads_textClear`: the assignment of an empty string to a text on the heap or in the object
    leaves an empty text with the same block.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {m : Memory}
  {r : Nat → Word} {n : Nat} {g : Flags} {bs : List (Word × Nat)}

/-- The ranges that the assignment may change: both objects, the stack and the text. -/
abbrev clearRanges (r : Nat → Word) (bs : List (Word × Nat)) : List (Word × Nat) :=
  (r 7, 32) :: (r 6, 32) :: (r 4 - 40#64, 40) :: bs

/-- The assignment of the empty string at RSI clears the text at RDI. -/
theorem leads_textClear (host : Host p lib fs) (code : Linked p CoreActiveAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (top : Shown (reads p) 8 (r 4, 8)) (stack : Owned (reads p) (writes p) 16 (r 4 - 40#64, 40))
    (object : Owned (reads p) (writes p) 8 (r 7, 32))
    (source : Owned (reads p) (writes p) 8 (r 6, 32))
    (taken : ∀ q ∈ [(r 7, 32), (r 6, 32), (r 4 - 40#64, 40)], H.Owned m q.1 q.2)
    (one : Apart (r 4 - 40#64, 48) (r 7, 32)) (two : Apart (r 4 - 40#64, 48) (r 6, 32))
    (off : Apart (r 7, 32) (r 6, 32)) (empty : readLE m (r 6) 8 = r 6 + 16#64)
    (none : readLE m (r 6 + 8#64) 8 = 0#64) (text : StringAt (user p) H (r 7) n bs m)
    (blocks : ∀ q ∈ bs, Apart (r 4 - 40#64, 48) q ∧ Apart q (r 6, 32)) :
    Leads p lib ⟨coreAMD64StringMoveBase, r, g, m, fs⟩
      (Handed H ⟨coreAMD64StringMoveBase, r, g, m, fs⟩ (clearRanges r bs) fun _ fin =>
        Since H [] (clearRanges r bs) 0 m fin ∧ StringAt (user p) H (r 7) 0 bs fin ∧
          readLE fin (r 6) 8 = r 6 + 16#64 ∧ readLE fin (r 6 + 8#64) 8 = 0#64) := by
  obtain ⟨size, d, ptr, place⟩ := text
  have own := place.own object
  have behind := place.behind
  have all : ∀ q ∈ clearRanges r bs, H.Owned m q.1 q.2 := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      at taken
    simp only [clearRanges, List.forall_mem_cons]
    exact ⟨taken.1, taken.2.1, taken.2.2,
      fun q mem => ((StringAt.mk size ⟨d, ptr, place⟩ :
        StringAt (user p) H (r 7) n bs m).used q mem).2⟩
  have byte : Part (d, 1) (d, n + 1) := .head (by omega)
  have inside : Part (d, 1) (r 7, 32) ∨ ∃ q ∈ bs, Part (d, 1) q := by
    rcases place with ⟨_, short, rfl⟩ | ⟨cap, rfl, _⟩
    · exact .inl (by region)
    · exact .inr ⟨_, .head _, .head (by omega)⟩
  have first : Owned (reads p) (writes p) 1 (d, 1) := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      owned_slice own (o := 0) (k := 1) (by omega)
  have gap : Apart (r 4 - 40#64, 48) (d, 1) := inside.elim (fun part => one.mono_right part)
    fun ⟨q, mem, part⟩ => (blocks q mem).1.mono_right part
  have gap' : Apart (d, 1) (r 6, 32) := inside.elim (fun part => off.mono part)
    fun ⟨q, mem, part⟩ => (blocks q mem).2.mono part
  refine (leads_stringClear host code link df stack top object source one two off empty none ptr
    first gap (behind.mono byte) gap').mono ?_
  rintro ⟨_, q, _, fin, _⟩ ⟨at_, top, kept, tls, df, step, done, done'⟩
  dsimp only at step done done'
  have wide : Changes (clearRanges r bs) m fin := step.parts (by
    simp only [clearRanges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    refine ⟨⟨_, .head _, by region⟩, ?_, ⟨_, .tail _ (.head _), by region⟩,
      ⟨_, .tail _ (.tail _ (.head _)), .refl⟩⟩
    exact inside.elim (fun part => ⟨_, .head _, part⟩) fun ⟨q, mem, part⟩ =>
      ⟨q, .tail _ (.tail _ (.tail _ mem)), part⟩)
  obtain ⟨_, block, _⟩ := Heap.same wide all
  have start : Copy m fin (r 7) (r 7) 8 := changes_copy step (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, (behind.mono byte).mono_right (by region), by region, by region⟩)
  have source' : Copy m fin (r 6) (r 6) 8 := changes_copy step (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, gap'.mono_right (by region), by region, by region⟩)
  refine ⟨⟨at_, top, kept, tls, df⟩, .changes wide all, .changes wide all,
    ⟨done, d, by x_fact, ?_⟩, by x_fact, done'⟩
  rcases place with ⟨rfl, _, at_⟩ | ⟨cap, rfl, fit, small, room, nonzero, mine, live, apart⟩
  · exact .inl ⟨rfl, Nat.zero_le _, at_⟩
  · have edge : Copy m fin (r 7 + 16#64) (r 7 + 16#64) 8 := changes_copy step (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨by region, (apart.mono (.head (by omega))).mono_right (by region), by region,
        by region⟩)
    exact .inr ⟨cap, rfl, Nat.zero_le _, small, by x_fact, nonzero, mine, block ▸ live, apart⟩

end BtcLean.Impl.ISA.X86.Chain
