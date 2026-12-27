import BtcLean.Impl.ISA.Core.CacheTableLayout

/-!
  # The fields of Core's signature cache

  The object holds the addresses of the three arrays of the table, the number
  of entries and the greatest number of moves.

  Checked claims:
  * The fields survive every change of the table.
-/

namespace BtcLean.Impl.ISA.Core.CacheTable

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The fields of the object. -/
structure Fields (T : CacheTable) (m : Memory) : Prop where
  /-- The first entry. -/
  slotsAt : readLE m (T.place + 208#64) 8 = T.slots
  /-- The number of entries. -/
  sizeAt : readLE m (T.place + 232#64) 4 = word T.size
  /-- The marks. -/
  marksAt : readLE m (T.place + 240#64) 8 = T.marks
  /-- The ages. -/
  epochsAt : readLE m (T.place + 248#64) 8 = T.epochs
  /-- The greatest number of moves. -/
  depthAt : readLE m (T.place + 296#64) 1 = T.depth

variable {T : CacheTable} {m heap : Memory} {rs : List (Word × Nat)}

/-- A field of the object that no new entry changes. -/
private theorem Layout.still (h : T.Layout) (o : Word) (n : Nat)
    (inside : (o - 208#64).toNat + n ≤ 152)
    (left : ∀ i : Fin n, 4 ≤ (o + BitVec.ofNat 64 i.val - 288#64).toNat)
    (right : ∀ i : Fin n, 56 ≤ (o + BitVec.ofNat 64 i.val - 304#64).toNat) :
    Clear T.moving (T.place + o) n := by
  have far {r : Word × Nat} (gap : Apart r T.object) : DisjointRead r.1 r.2 (T.place + o) n :=
    (gap.mono_right (.offsets inside)).reads
  simp only [Clear, moving, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨.atOffsets _ left, .atOffsets _ right, far h.slotsObject, far h.marksObject,
    far h.epochsObject⟩

/-- The fields survive a change of the table and of ranges that miss the
object. -/
theorem Fields.after (h : T.Fields m) (l : T.Layout) (keep : Changes (rs ++ T.moving) m heap)
    (miss : Clear rs (T.place + 208#64) 152) : T.Fields heap := by
  have go (o : Word) (n : Nat) (inside : (o - 208#64).toNat + n ≤ 152)
      (left : ∀ i : Fin n, 4 ≤ (o + BitVec.ofNat 64 i.val - 288#64).toNat)
      (right : ∀ i : Fin n, 56 ≤ (o + BitVec.ofNat 64 i.val - 304#64).toNat) :
      readLE heap (T.place + o) n = readLE m (T.place + o) n := by
    refine keep.read fun r mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · exact ((Apart.of_reads (r := T.object) (miss r mem)).mono_right (.offsets inside)).reads
    · exact l.still o n inside left right r mem
  exact ⟨(go _ _ (by decide) (by decide) (by decide)).trans h.slotsAt,
    (go _ _ (by decide) (by decide) (by decide)).trans h.sizeAt,
    (go _ _ (by decide) (by decide) (by decide)).trans h.marksAt,
    (go _ _ (by decide) (by decide) (by decide)).trans h.epochsAt,
    (go _ _ (by decide) (by decide) (by decide)).trans h.depthAt⟩

end BtcLean.Impl.ISA.Core.CacheTable
