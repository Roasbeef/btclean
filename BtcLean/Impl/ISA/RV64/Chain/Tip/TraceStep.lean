import BtcLean.Impl.ISA.RV64.Chain.Tip.RangesKept
import BtcLean.Impl.ISA.RV64.Chain.Tip.TraceAt

/-!
  # A new record in the list of connected blocks

  Checked claims:
  * `entries_append`: two runs of words that follow each other are one run.
  * `EntryVector.kept`: a vector survives a step that keeps its ranges.
  * `TraceAt.slot`: the empty record at the end of the list.
  * `TraceAt.filled`: the list after the program has stored a block in the empty record.
  * `TraceAt.added`: the list after the program has also added a new empty record.
  * `TraceAt.moved`: the list in a new block with a new empty record.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {a b E x y z : Word} {cap : Nat}
  {xs : List TipBlock} {vs ws : List Word} {h : TipBlock} {m heap : Memory}

/-- Two runs of words that follow each other are one run. -/
theorem entries_append (one : EntriesAt a vs m)
    (two : EntriesAt (a + BitVec.ofNat 64 (8 * vs.length)) ws m) : EntriesAt a (vs ++ ws) m :=
  fun i e item => by
  by_cases low : i < vs.length
  · rw [List.getElem?_append_left low] at item
    exact one i e item
  · rw [List.getElem?_append_right (by omega)] at item
    have := two _ e item
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add,
      show 8 * vs.length + 8 * (i - vs.length) = 8 * i by omega] at this

/-- Three words in a row. -/
theorem entries_three (one : readLE m a 8 = x) (two : readLE m (a + 8#64) 8 = y)
    (three : readLE m (a + 16#64) 8 = z) : EntriesAt a [x, y, z] m := fun i e item => by
  match i with
  | 0 => simpa [one] using item
  | 1 => simpa [two] using item
  | 2 => simpa [three] using item
  | _ + 3 => simp at item

/-- The program may use a record of a list. -/
theorem owned_record {read write : Word → Prop} {i : Nat}
    (own : Owned read write 8 (b, 8 * (3 * cap))) (lt : i < cap) :
    Owned read write 8 (b + BitVec.ofNat 64 (24 * i), 24) := by
  have inside := owned_slice own (o := 24 * i) (k := 24) (by omega)
  have aligned := own.aligned
  refine ⟨⟨?_, inside.read⟩, inside.write⟩
  dsimp only at aligned ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Two different places in a list. -/
theorem place_ne {i j : Nat} (lt : i < j) (small : j < 2 ^ 64) :
    b + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j := fun same => by
  have := congrArg BitVec.toNat ((BitVec.add_right_inj b).mp same)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt small] at this
  omega

/-- The vector survives a step that keeps its ranges. -/
theorem EntryVector.kept {D : List (Word × Nat)} (v : EntryVector p H a b cap vs m)
    (same : RangesKept H D m heap) (one : (a, 24) ∈ D) (two : (b, 8 * cap) ∈ D)
    (taken : H.Owned heap a 24) : EntryVector p H a b cap vs heap := by
  have object : Copy m heap a a 24 := same.copies _ one
  have block : Copy m heap b b (8 * cap) := same.copies _ two
  obtain ⟨own, _, first, last, edge, fit, small, array, live, gap, items⟩ := v
  refine ⟨own, taken, by rv_fact, by rv_fact, by rv_fact, fit, small, array, live.imp id ?_, gap,
    items.copied (copy_head block (by omega))⟩
  exact fun ⟨pos, nonzero, live⟩ =>
    ⟨pos, nonzero, same.blocks _ _ (by omega) nonzero two live⟩

/-- The empty record at the end of the list. -/
theorem TraceAt.slot (t : TraceAt p H a b cap xs m)
    (place : E = b + BitVec.ofNat 64 (24 * xs.length)) :
    xs.length + 1 ≤ cap ∧ 24 * cap ≤ largeLimit ∧ readLE m a 8 = b ∧
      readLE m (a + 8#64) 8 = E + 24#64 ∧
        readLE m (a + 16#64) 8 = b + BitVec.ofNat 64 (24 * cap) ∧ readLE m E 8 = 0#64 ∧
          readLE m (E + 8#64) 8 = 0#64 ∧ readLE m (E + 16#64) 8 = 0#64 ∧
            Owned p.readable p.writable 8 (E, 24) ∧ Part (E, 24) (b, 8 * (3 * cap)) := by
  have fit := t.fit
  have small := t.small
  have last := t.last
  have edge := t.edge
  rw [List.length_append, recordWords_length, show [0#64, 0#64, 0#64].length = 3 from rfl] at fit
  rw [List.length_append, recordWords_length, show [0#64, 0#64, 0#64].length = 3 from rfl,
    show 8 * (3 * xs.length + 3) = 24 * xs.length + 24 by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc, ← place] at last
  rw [show 8 * (3 * cap) = 24 * cap by omega] at edge
  have item (i : Nat) (lt : i < 3) : readLE m (E + BitVec.ofNat 64 (8 * i)) 8 = 0#64 := by
    have := t.items (3 * xs.length + i) 0#64 (by
      rw [List.getElem?_append_right (by rw [recordWords_length]; omega), recordWords_length,
        Nat.add_sub_cancel_left]
      match i, lt with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl)
    rwa [show 8 * (3 * xs.length + i) = 24 * xs.length + 8 * i by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc, ← place] at this
  have first := item 0 (by decide)
  rw [BitVec.add_zero] at first
  have inside : 24 * xs.length + 24 ≤ 8 * (3 * cap) := by omega
  exact ⟨by omega, by omega, t.first, last, edge, first, item 1 (by decide), item 2 (by decide),
    place ▸ owned_record t.own (by omega), place ▸ part_slice inside⟩

/-- The list after the program has stored a block in the empty record. -/
theorem TraceAt.filled (t : TraceAt p H a b cap xs m)
    (place : E = b + BitVec.ofNat 64 (24 * xs.length)) (stores : Changes [(E, 24)] m heap)
    (one : readLE heap E 8 = h.entry) (two : readLE heap (E + 8#64) 8 = h.block)
    (three : readLE heap (E + 16#64) 8 = h.control) :
    EntryVector p H a b (3 * cap) (recordWords (xs ++ [h])) heap := by
  have part := (t.slot place).2.2.2.2.2.2.2.2.2
  have block := t.block
  obtain ⟨own, taken, first, last, edge, fit, small, array, live, gap, items⟩ := t
  have size : (recordWords (xs ++ [h])).length = (recordWords xs ++ [0#64, 0#64, 0#64]).length := by
    rw [recordWords_append, List.length_append, List.length_append]
    rfl
  have step : Since H [] [(b, 8 * (3 * cap))] 0 m heap :=
    .changes (stores.parts (List.forall_mem_singleton.mpr ⟨_, .head _, part⟩))
      (List.forall_mem_singleton.mpr block)
  have object : Copy m heap a a 24 :=
    changes_copy stores (List.forall_mem_singleton.mpr (gap.symm.mono part))
  refine ⟨own, step.owned taken, by rv_fact, ?_, by rv_fact, by rwa [size], small, array,
    live.imp id ?_, gap, ?_⟩
  · rw [size]
    rv_fact
  · rintro ⟨pos, nonzero, live⟩
    exact ⟨pos, nonzero, step.blocks _ _ (by omega) nonzero live (by simp)⟩
  · rw [recordWords_append]
    rw [List.length_append, recordWords_length, show [0#64, 0#64, 0#64].length = 3 from rfl] at fit
    unfold largeLimit at small
    have front := items.take (recordWords xs).length
    rw [List.take_left] at front
    refine entries_append (front.copied (changes_copy stores (List.forall_mem_singleton.mpr ?_)))
      ?_
    · have := slice_apart (a := b) (o := 0) (k := 8 * (recordWords xs).length)
        (q := 24 * xs.length) (j := 24) (by rw [recordWords_length]; omega) (by omega)
      rwa [BitVec.add_zero, ← place] at this
    · rw [recordWords_length, show 8 * (3 * xs.length) = 24 * xs.length by omega, ← place]
      exact entries_three one two three

/-- The list after the program has added an empty record behind a filled one. -/
theorem TraceAt.added (t : EntryVector p H a b (3 * cap) (recordWords xs) m)
    (space : xs.length + 1 ≤ cap) (place : E = b + BitVec.ofNat 64 (24 * xs.length))
    (stores : Changes [(E, 24), (a + 8#64, 8)] m heap) (one : readLE heap E 8 = 0#64)
    (two : readLE heap (E + 8#64) 8 = 0#64) (three : readLE heap (E + 16#64) 8 = 0#64)
    (last : readLE heap (a + 8#64) 8 = E + 24#64) : TraceAt p H a b cap xs heap := by
  have start : b + BitVec.ofNat 64 (8 * (recordWords xs).length) = E := by
    rw [recordWords_length, place, show 8 * (3 * xs.length) = 24 * xs.length by omega]
  refine (t.extended (n := 3) (T := (0#64, 0)) (by rw [recordWords_length]; omega) ?_ ?_ ?_
    (fun _ lt => absurd lt (Nat.not_lt_zero _)) ?_ ?_).1
  · rw [start]
    exact stores.parts (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨_, .head _, .refl⟩, ⟨_, .tail _ (.head _), .refl⟩⟩)
  · exact fun _ hit => absurd hit (Nat.not_lt_zero _)
  · exact fun _ hit => absurd hit (Nat.not_lt_zero _)
  · rw [start]
    exact zeros_front (n := 2) one (zeros_front (n := 1) two (by
      rw [BitVec.add_assoc]
      exact zeros_front (n := 0) three fun _ lt => absurd lt (Nat.not_lt_zero _)))
  · rw [last, place, recordWords_length, Nat.mul_add,
      show 8 * (3 * xs.length) = 24 * xs.length by omega, BitVec.ofNat_add, BitVec.add_assoc]

/-- The list in a new block. The program has copied the records and has added an empty one. -/
theorem TraceAt.moved {c : Word} {room : Nat} (t : EntryVector p H a b (3 * cap) (recordWords xs) m)
    (space : xs.length + 1 ≤ room) (small : 24 * room ≤ largeLimit)
    (copy : Copy m heap c b (24 * xs.length)) (place : E = c + BitVec.ofNat 64 (24 * xs.length))
    (one : readLE heap E 8 = 0#64) (two : readLE heap (E + 8#64) 8 = 0#64)
    (three : readLE heap (E + 16#64) 8 = 0#64) (first : readLE heap a 8 = c)
    (last : readLE heap (a + 8#64) 8 = E + 24#64)
    (edge : readLE heap (a + 16#64) 8 = c + BitVec.ofNat 64 (24 * room))
    (taken : H.Owned heap a 24) (own : Owned p.readable p.writable 8 (c, 24 * room))
    (nonzero : c ≠ 0#64) (live : H.block heap c (24 * room)) (gap : Apart (a, 24) (c, 24 * room)) :
    TraceAt p H a c room xs heap := by
  have same : 24 * room = 8 * (3 * room) := by omega
  rw [same] at small edge own live gap
  have start : c + BitVec.ofNat 64 (8 * (recordWords xs).length) = E := by
    rw [recordWords_length, place, show 8 * (3 * xs.length) = 24 * xs.length by omega]
  refine ⟨t.object, taken, first, ?_, edge, ?_, small, own, .inr ⟨by omega, nonzero, live⟩, gap,
    entries_grown (n := 3) t.items (by
      rwa [recordWords_length, show 8 * (3 * xs.length) = 24 * xs.length by omega]) ?_⟩
  · rw [List.length_append, Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc, start]
    exact last
  · rw [List.length_append, recordWords_length, show [0#64, 0#64, 0#64].length = 3 from rfl]
    omega
  · rw [start]
    exact zeros_front (n := 2) one (zeros_front (n := 1) two (by
      rw [BitVec.add_assoc]
      exact zeros_front (n := 0) three fun _ lt => absurd lt (Nat.not_lt_zero _)))

end BtcLean.Impl.ISA.RV64.Chain
