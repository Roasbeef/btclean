import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheLink
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.InsertNode.Site

/-!
# A coin cache with a new entry

Checked claims:

* `CacheShape.linked_ranges`: an entry without a coin adds no range.
* `CacheAt.linked`: the cache is complete when the new node is in the list of the entries.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {v : Word} {s : CacheShape} {e : Entry}
  {es : List Entry} {q : Word × Nat} {m heap : Memory}

/-- The parts of a cache whose list has the entries `es`. No cell of the pool is left over. -/
def CacheShape.linked (s : CacheShape) (es : List Entry) : CacheShape :=
  { s with entries := es, extra := [] }

/-- An entry without a coin adds no range. -/
theorem CacheShape.linked_ranges (order : es.Perm (e :: s.entries)) (blank : e.coin = none) :
    ((s.linked es).ranges v).Perm (s.ranges v) := by
  have blocks : (es.flatMap Entry.blocks).Perm (s.entries.flatMap Entry.blocks) := by
    refine (order.flatMap_right _).trans ?_
    rw [List.flatMap_cons, Entry.blocks, blank]
    exact .rfl
  exact .cons _ (.append_left _ (.append_left _ blocks))

/-- The cache after the function has linked the entry `e`. The range `q` is the stack. -/
theorem CacheAt.linked (h : CacheAt p H v s m) (entry : CacheEntryAt p H e m)
    (extra : s.extra = [e.range]) (blank : e.coin = none)
    (plain : e.dirty = false ∧ e.fresh = false) (new : ∀ d ∈ s.entries, d.key ≠ e.key)
    (less : s.entries.length < entryLimit) (stack : H.Owned m q.1 q.2)
    (off : ∀ f ∈ s.ranges v, Apart q f) (changes : Changes (q :: linkWork v s e) m heap)
    (order : es.Perm (e :: s.entries))
    (row : ∃ slot, RowAt heap s.array (v + 408#64) s.count slot (es.map Entry.node) ∧
      ∀ d ∈ es, slot d.node = s.bucketOf d.key)
    (size : readLE heap (v + 416#64) 8 = BitVec.ofNat 64 (s.entries.length + 1)) :
    CacheAt p H v (s.linked es) heap := by
  have lone : e.range ∈ s.extra := extra ▸ .head _
  have since := Since.changes (H := H) changes
    (List.forall_mem_cons.mpr ⟨stack, h.link_taken entry.taken⟩)
  have step : Through H H.room [] (q :: linkWork v s e) 0 m heap := since.plain
  have pool (f : Word × Nat) (mem : f ∈ poolParts s.pool s.links s.chunks) : Apart q f :=
    off f (.tail _ (List.mem_append_left _ mem))
  have away : TableRange v s q := .inr (.inr (.inr (.inr fun f mem => off f (by
    simp only [CacheShape.ranges, List.mem_cons, List.mem_append] at mem ⊢
    tauto))))
  have range : ∀ w ∈ [] ++ q :: linkWork v s e, TableRange v s w :=
    List.forall_mem_cons.mpr ⟨away, h.link_range lone⟩
  have word (o k : Nat) (fit : o + k ≤ 392) := h.kept_word step range fit
  have high (o k : Nat) (part : Part (v + BitVec.ofNat 64 o, k) (v + 392#64, 16) ∨
      Part (v + BitVec.ofNat 64 o, k) (v + 424#64, 16)) :
      readLE heap (v + BitVec.ofNat 64 o) k = readLE m (v + BitVec.ofNat 64 o) k := by
    have whole : Part (v + BitVec.ofNat 64 o, k) (v, 456) := part.elim
      (fun part => part.trans (part_slice (o := 392) (by omega)))
      fun part => part.trans (part_slice (o := 424) (by omega))
    exact read_copied (step.copy (taken_part h.taken whole) (List.forall_mem_cons.mpr
      ⟨(off _ (.head _)).mono_right whole, h.link_words lone part⟩))
  have length : es.length = s.entries.length + 1 := order.length_eq
  have mem (d : Entry) : d ∈ es ↔ d = e ∨ d ∈ s.entries := by
    rw [order.mem_iff, List.mem_cons]
  have blocks : (es.flatMap Entry.blocks).Perm (s.entries.flatMap Entry.blocks) := by
    refine (order.flatMap_right _).trans ?_
    rw [List.flatMap_cons, Entry.blocks, blank]
    exact .rfl
  have cells : (s.linked es).cells.Perm s.cells := by
    refine .append_left _ ?_
    rw [extra, CacheShape.linked, List.append_nil]
    exact (order.map _).trans (List.perm_append_singleton _ _).symm
  exact
    { object := h.object
      taken := step.owned h.taken (by simp)
      k0 := (word 368 8 (by omega)).trans h.k0
      k1 := (word 376 8 (by omega)).trans h.k1
      pool := (word 384 8 (by omega)).trans h.pool
      array := (high 392 8 (.inl (.head (by omega)))).trans h.array
      count := (high 400 8 (.inl (by region))).trans h.count
      size := size.trans (congrArg _ length.symm)
      factor := (high 424 4 (.inr (.head (by omega)))).trans h.factor
      some := h.some
      few := h.few
      less := by
        rw [CacheShape.linked, length]
        exact less
      owned := h.owned
      held := h.held.imp id (Or.imp id fun ⟨many, live, nonzero⟩ =>
        ⟨many, step.blocks _ _ (by dsimp only [CacheShape.linked]; omega) nonzero live
          (outside_iff.mpr (by simp)),
          nonzero⟩)
      row := row
      entries := fun d at_ => by
        rcases (mem d).mp at_ with rfl | at_
        · refine entry.lone blank step (by simp) (List.forall_mem_cons.mpr ⟨?_, h.link_body lone⟩)
          exact (h.pooled.off (CacheShape.cell_mem (CacheShape.lone_cell
            (List.mem_append_right _ lone))) pool).mono_right (part_slice (o := 8) (by omega))
        · exact h.kept_entry step range (by simp) at_
      distinct := ((order.map Entry.key).nodup_iff).mpr (List.nodup_cons.mpr
        ⟨fun at_ => by
          obtain ⟨d, inside, eq⟩ := List.mem_map.mp at_
          exact new d inside eq, h.distinct⟩)
      ring := h.kept_ring step range
      once := h.once
      ringed := fun x => (h.ringed x).trans
        ⟨fun ⟨d, at_, all⟩ => ⟨d, (mem d).mpr (.inr at_), all⟩, fun ⟨d, at_, flag, all⟩ => by
          rcases (mem d).mp at_ with rfl | at_
          · simp [plain] at flag
          · exact ⟨d, at_, flag, all⟩⟩
      pooled := (h.pooled.through step (by simp) (List.forall_mem_cons.mpr
        ⟨.inr pool, h.link_pool lone⟩)).perm cells
      apart := h.ranges_new blocks h.pooled.parts .refl fun c at_ f inside =>
        (h.large_off at_ f inside).symm }

end BtcLean.Impl.ISA.RV64.Chain
