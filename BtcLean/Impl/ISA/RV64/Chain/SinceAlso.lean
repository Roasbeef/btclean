import BtcLean.Impl.ISA.RV64.Chain.MostWork.Anew

/-!
  # Steps of a loop that returns blocks

  A loop may request blocks in one iteration and return them in a later one. It may also write
  blocks that an earlier iteration requested. The footprint of the loop then lists the ranges at
  its start, and each returned block lay in those ranges or in unused memory.

  Checked claims:
  * `Since.also`: two steps in a row. The later step may write and return blocks that were not
    in use at the start. The returned blocks add up.
  * `Anew.later`: a block that is new or returned at a later time is so at the start.
  * `Anew.apart`: such a block is apart from a range in use that is clear of the listed ranges.
  * `Changes.split`: stores to two groups of ranges are two steps.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {ok : Word → Prop} {H : Heap ok}
  {G L W Q X gone rs ss : List (Word × Nat)} {c d n : Nat} {m mid heap : Memory} {a : Word}
  {b g q r : Word × Nat}

/-- A part of a listed range is new or listed. -/
theorem Anew.of_part (mem : r ∈ G) (part : Part q r) : Anew H G m q :=
  fun x hit _ away => outside_iff.mp away r mem (part x hit)

/-- A block that is not in use is new. -/
theorem Anew.of_unused (new : Unused H m q) : Anew H G m q :=
  fun x hit own => absurd own (new x hit)

/-- A block that is new or listed at a later time is new or listed at the start. -/
theorem Anew.later (h : Since H gone W c m mid) (new : Anew H L mid g)
    (each : ∀ r ∈ L, Anew H G m r) (freed : ∀ r ∈ gone, Anew H G m r) : Anew H G m g := by
  intro x hit own away
  by_cases out : Outside gone x
  · refine new x hit (h.used x own out) (outside_iff.mpr fun r mem inside => ?_)
    exact each r mem x inside own away
  · refine out fun r mem => Nat.le_of_not_lt fun inside => ?_
    exact freed r mem x inside own away

/-- A new block is apart from a range in use that is clear of the listed ranges. -/
theorem Anew.apart (new : Anew H X m g) (own : H.Owned m a n) (gap : ∀ x ∈ X, Apart x (a, n)) :
    Apart g (a, n) := by
  intro x hit other
  exact new x hit (own.hit (r := (a, n)) other)
    (outside_iff.mpr fun r mem inside => gap r mem x inside other)

/-- Two steps in a row. The later step writes listed or new ranges only, and it may return more
blocks. -/
theorem Since.also (h : Since H G W c m mid) (k : Since H gone Q d mid heap)
    (inside : ∀ q ∈ Q, Anew H W m q) : Since H (G ++ gone) W (c + d) m heap := by
  have first' {x : Word} (away : Outside (G ++ gone) x) : Outside G x := fun q mem =>
    away q (List.mem_append_left _ mem)
  have second' {x : Word} (away : Outside (G ++ gone) x) : Outside gone x := fun q mem =>
    away q (List.mem_append_right _ mem)
  refine ⟨fun x own gap => ?_, fun x own away => k.used x (h.used x own (first' away))
      (second' away),
    fun a j pos nonzero live ne => k.blocks a j pos nonzero
      (h.blocks a j pos nonzero live fun b mem => ne b (List.mem_append_left _ mem))
      fun b mem => ne b (List.mem_append_right _ mem), fun j all => ?_⟩
  · have away : Outside (G ++ gone) x := fun q mem => gap q (List.mem_append_left _ mem)
    have clear : Outside W x := fun q mem => gap q (List.mem_append_right _ mem)
    have first := h.keeps x own (outside_iff.mpr fun q mem => ?_)
    · have second := k.keeps x first.2 (outside_iff.mpr fun q mem hit => ?_)
      · exact ⟨second.1.trans first.1, second.2⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact outside_iff.mp (second' away) q mem hit
      · exact inside q mem x hit own clear
    rcases List.mem_append.mp mem with mem | mem
    · exact outside_iff.mp (first' away) q mem
    · exact outside_iff.mp clear q mem
  · refine k.room j (h.room _ ?_)
    rwa [Nat.add_assoc, Nat.add_comm d]

/-- Stores to two groups of ranges are stores to the first group and then to the second. -/
theorem Changes.split (h : Changes (rs ++ ss) m heap) :
    ∃ mid, Changes rs m mid ∧ Changes ss mid heap ∧ ∀ x, Outside ss x → mid x = heap x := by
  classical
  refine ⟨fun x => if Outside ss x then heap x else m x, fun x away => ?_, fun x away => ?_,
    fun x away => ?_⟩
  · dsimp only
    split
    · next other =>
        exact h x fun r mem => (List.mem_append.mp mem).elim (away r) (other r)
    · rfl
  · dsimp only
    exact (ite_eq_left away).symm
  · dsimp only
    exact ite_eq_left away

end BtcLean.Impl.ISA.RV64.Chain
