import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheKept

/-!
# What a change of one entry of a coin cache leaves alone

A function that changes one entry `x` may change the ranges of the table, the pointers of the ring
of the changed entries, and the flags and the coin of the entry. The other entries and the other
words of the object keep their values.

Checked claims:

* `EditRange.outside`: a range outside the cache may change.
* `CacheAt.edit_entry`: another entry survives.
* `CacheAt.edit_word`: so do the other words of the object.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {v : Word} {s : CacheShape} {e x : Entry}
  {q c w : Word × Nat} {F T : List (Word × Nat)} {R : Memory → Nat → Prop} {k n o : Nat}
  {m heap : Memory}

/-- A range that a change of the entry `x` may write. -/
def EditRange (v : Word) (s : CacheShape) (x : Entry) (q : Word × Nat) : Prop :=
  TableRange v s q ∨ Part q (v + 296#64, 16) ∨ (∃ e ∈ s.entries, Part q (e.node + 48#64, 16)) ∨
    Part q (x.node + 64#64, 56)

/-- A range outside the cache is such a range. -/
theorem EditRange.outside (h : CacheAt p H v s m) (off : ∀ f ∈ s.ranges v, Apart q f) :
    EditRange v s x q := .inl (h.table_outside off)

/-- The contents of another entry. -/
theorem CacheAt.edit_node (h : CacheAt p H v s m) (range : EditRange v s x q)
    (at_ : x ∈ s.entries) (mem : e ∈ s.entries) (ne : x.node ≠ e.node)
    (part : Part c (e.node + 8#64, 40) ∨ Part c (e.node + 64#64, 56)) : Apart q c := by
  have body : Part c (e.node + 8#64, 112) := part.elim (fun part => part.trans (.head (by omega)))
    fun part => part.trans (by region)
  have whole : Part c e.range := body.trans (part_slice (o := 8) (by omega))
  rcases range with range | here | ⟨d, inside, here⟩ | here
  · exact h.kept_node range mem body
  · exact ((h.cell_off (CacheShape.range_mem mem)).mono
      (here.trans (part_slice (o := 296) (by omega)))).mono_right whole
  · by_cases eq : d.node = e.node
    · rw [eq] at here
      rcases part with part | part
      · exact (Apart.mono (by region) here).mono_right part
      · exact (Apart.mono (by region) here).mono_right part
    · exact ((h.entries_apart inside mem eq).mono
        (here.trans (part_slice (o := 48) (by omega)))).mono_right whole
  · exact ((h.entries_apart at_ mem ne).mono
      (here.trans (part_slice (o := 64) (by omega)))).mono_right whole

/-- The scripts of the entries. -/
theorem CacheAt.edit_block (h : CacheAt p H v s m) (range : EditRange v s x q)
    (at_ : x ∈ s.entries) (mem : e ∈ s.entries) (inside : c ∈ e.blocks) : Apart q c := by
  have off := h.script_off mem inside
  have pool : ∀ f ∈ poolParts s.pool s.links s.chunks, Apart c f := fun f at_ =>
    (off f (.tail _ (List.mem_append_left _ at_))).symm
  have node (d : Entry) (mem : d ∈ s.entries) : Apart d.range c :=
    (h.pooled.off (CacheShape.range_mem mem) pool).symm
  rcases range with range | here | ⟨d, inside, here⟩ | here
  · exact h.kept_block range mem inside
  · exact (off _ (.head _)).mono (here.trans (part_slice (o := 296) (by omega)))
  · exact (node d inside).mono (here.trans (part_slice (o := 48) (by omega)))
  · exact (node x at_).mono (here.trans (part_slice (o := 64) (by omega)))

/-- Another entry survives. -/
theorem CacheAt.edit_entry (h : CacheAt p H v s m) (step : Through H R F T k m heap)
    (left : ∀ q ∈ F, ∀ f ∈ s.ranges v, Apart q f) (range : ∀ q ∈ T, EditRange v s x q)
    (at_ : x ∈ s.entries) (mem : e ∈ s.entries) (ne : x.node ≠ e.node) :
    CacheEntryAt p H e heap := by
  have entry := h.entries e mem
  have range : ∀ q ∈ F ++ T, EditRange v s x q :=
    List.forall_mem_append.mpr ⟨fun q mem => .outside h (left q mem), range⟩
  refine entry.through step (step.owned entry.taken fun f at_ => h.node_off mem (left f at_))
    fun b part q inside => ?_
  simp only [Entry.body, List.mem_cons] at part
  rcases part with rfl | rfl | part
  · exact h.edit_node (range q inside) at_ mem ne (.inl .refl)
  · exact h.edit_node (range q inside) at_ mem ne (.inr .refl)
  · exact h.edit_block (range q inside) at_ mem part

/-- The other words of the object. -/
theorem CacheAt.edit_word (h : CacheAt p H v s m) (step : Through H R F T k m heap)
    (left : ∀ q ∈ F, ∀ f ∈ s.ranges v, Apart q f) (range : ∀ q ∈ T, EditRange v s x q)
    (at_ : x ∈ s.entries) (fit : o + n ≤ 56 ∨ 256 ≤ o ∧ o + n ≤ 296 ∨ 312 ≤ o ∧ o + n ≤ 392) :
    Copy m heap (v + BitVec.ofNat 64 o) (v + BitVec.ofNat 64 o) n := by
  have whole : Part (v + BitVec.ofNat 64 o, n) (v, 456) := part_slice (by omega)
  have node (d : Entry) (mem : d ∈ s.entries) : Apart d.range (v, 456) :=
    (h.cell_off (CacheShape.range_mem mem)).symm
  have range : ∀ q ∈ F ++ T, EditRange v s x q :=
    List.forall_mem_append.mpr ⟨fun q mem => .outside h (left q mem), range⟩
  refine step.copy (taken_part h.taken whole) fun q mem => ?_
  rcases range q mem with range | here | ⟨d, inside, here⟩ | here
  · refine h.kept_object range ?_
    rcases fit with fit | fit | fit
    · exact .inl (part_slice fit)
    · exact .inr (table_slice (by omega))
    · exact .inr (table_slice (by omega))
  · refine Apart.mono ?_ here
    rcases fit with fit | fit | fit
    · exact slice_apart (a := v) (o := o) (k := n) (q := 296) (j := 16) (by omega) (by omega)
    · exact slice_apart (a := v) (o := o) (k := n) (q := 296) (j := 16) (by omega) (by omega)
    · exact (slice_apart (a := v) (o := 296) (k := 16) (q := o) (j := n) (by omega)
        (by omega)).symm
  · exact ((node d inside).mono (here.trans (part_slice (o := 48) (by omega)))).mono_right whole
  · exact ((node x at_).mono (here.trans (part_slice (o := 64) (by omega)))).mono_right whole

end BtcLean.Impl.ISA.RV64.Chain
