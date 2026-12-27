import BtcLean.Impl.ISA.RV64.Chain.HeaderIndexAt
import BtcLean.Impl.ISA.RV64.Chain.IndexSet

/-!
  # A changed status or set in the index of all headers in Core on RV64

  Checked claims:
  * `HeaderIndexAt.renewed`: the index holds again after a step that changes the status of
    entries and the set of changed entries.
  * `HeaderIndexAt.flagged`: it holds after a store of the status that keeps the flag for a
    failed block.
  * `HeaderIndexAt.joined`: it holds after an insertion into the set of changed entries.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The index with another set of changed entries. -/
abbrev HeaderIndex.withChanged (I : HeaderIndex) (t : Shape) (key : Word → Word) : HeaderIndex :=
  { I with changed := t, changedKey := key }

/-- The memory that keeps its bytes when the program marks entries: the pointer, the links of
the table and the set of failed entries. -/
def HeaderIndex.steady (I : HeaderIndex) (c : Word) : List (Word × Nat) :=
  (c + 3312#64, 8) :: (linkParts (c + 2528#64) I.array I.buckets I.nodes ++ I.failures c)

/-- The memory of the index without the set of changed entries. -/
def HeaderIndex.others (I : HeaderIndex) (c : Word) : List (Word × Nat) :=
  (c + 3312#64, 8) :: (c + 2528#64, 56) ::
    (tableParts (c + 2528#64) I.array I.buckets I.nodes ++ I.failures c)

variable {p : Permissions} {ok : Word → Prop} {H : Heap ok} {c : Word} {I : HeaderIndex}
  {S : List (Word × Nat)} {d : Nat} {t : Shape} {key : Word → Word} {m heap : Memory}

/-- The index holds again after a step that changes the status of entries and the set of
changed entries. -/
theorem HeaderIndexAt.renewed (h : HeaderIndexAt p H c I m) (step : Since H [] S d m heap)
    (same : Frozen p m heap) (null : ¬p.readable 0#64)
    (set : PointersAt p H (c + 2176#64) t key heap)
    (gap : ∀ s ∈ S, ∀ q ∈ I.steady c, Apart s q)
    (marks : ∀ y ∈ I.nodes, readLE m (y + 128#64) 4 &&& 32#64 ≠ 0#64 →
      readLE heap (y + 128#64) 4 &&& 32#64 ≠ 0#64)
    (clear : ∀ s ∈ setParts (c + 2176#64) t.list, ∀ q ∈ I.others c, Apart s q) :
    HeaderIndexAt p H c (I.withChanged t key) heap := by
  have inside {q : Word × Nat} (mem : q ∈ I.failures c) : q ∈ I.steady c :=
    .tail _ (List.mem_append_right _ mem)
  have split {q : Word × Nat} (mem : q ∈ (I.withChanged t key).tables c) :
      q ∈ I.tables c ∨ q ∈ setParts (c + 2176#64) t.list := by
    simp only [HeaderIndex.tables_eq, List.mem_cons, List.mem_append] at mem ⊢
    rcases mem with mem | mem | mem
    · exact .inl (.inl mem)
    · exact .inl (.inr (.inl mem))
    · exact .inr mem
  refine
    { table := h.table.linked step same null fun s mem => .inr fun q part =>
        gap s mem q (.tail _ (List.mem_append_left _ part))
      entries := fun y mem => (h.entries y mem).frozen same
      closed := h.closed
      low := h.low
      status := h.status
      changed := set
      failed := h.failed.since step fun s mem q part => gap s mem q (inside part)
      marked := fun s mem => ?_
      slot := h.slot
      slotTaken := step.owned h.slotTaken
      slotValue := ?_
      bestWork := h.bestWork
      changedGap := fun s mem q part => clear s mem q ?_
      failedGap := fun s mem q part => ?_
      slotGap := fun q mem => ?_ }
  · obtain ⟨y, inside, name, flag⟩ := h.marked s mem
    exact ⟨y, inside, name, marks y inside flag⟩
  · have pointer : Copy m heap (c + 3312#64) (c + 3312#64) 8 :=
      step.copy h.slotTaken fun s mem => gap s mem _ (.head _)
    have value := h.slotValue
    rv_fact
  · rcases List.mem_cons.mp part with rfl | part
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (List.mem_append_left _ part))
  · rcases split part with part | part
    · exact h.failedGap s mem q part
    · exact (clear q part s (.tail _ (.tail _ (List.mem_append_right _ mem)))).symm
  · rcases List.mem_append.mp mem with mem | mem
    · rcases split mem with mem | mem
      · exact h.slotGap q (List.mem_append_left _ mem)
      · exact (clear q mem _ (.head _)).symm
    · exact h.slotGap q (List.mem_append_right _ mem)

/-- The set of changed entries is apart from the rest of the index. -/
theorem HeaderIndexAt.changed_apart (h : HeaderIndexAt p H c I m) :
    ∀ s ∈ setParts (c + 2176#64) I.changed.list, ∀ q ∈ I.others c, Apart s q := by
  intro s mem q part
  have own : s ∈ I.tables c := by
    simp only [HeaderIndex.tables_eq, List.mem_cons, List.mem_append, mem, or_true]
  simp only [HeaderIndex.others, List.mem_cons, List.mem_append] at part
  rcases part with rfl | rfl | part | part
  · exact (h.slotGap s (List.mem_append_left _ own)).symm
  · exact h.changedGap s mem _ (.head _)
  · exact h.changedGap s mem _ (.tail _ part)
  · exact (h.failedGap q part s own).symm

/-- The status of an entry is apart from the bytes that keep their values. -/
theorem HeaderIndexAt.status_apart (h : HeaderIndexAt p H c I m) {y : Word} (mem : y ∈ I.nodes) :
    ∀ q ∈ I.steady c, Apart (y + 128#64, 4) q := by
  intro q part
  have node : (y, 200) ∈ tableParts (c + 2528#64) I.array I.buckets I.nodes := by
    simp [tableParts, mem]
  have own : (y, 200) ∈ I.tables c := by
    simp only [HeaderIndex.tables_eq, List.mem_cons, List.mem_append, node, true_or, or_true]
  have inner : Part (y + 128#64, 4) (y, 200) := by region
  have shown := (h.table.nodes y mem).shown
  obtain ⟨first, second, rest⟩ := by
    simpa only [tableParts, List.pairwise_cons] using h.table.apart
  simp only [HeaderIndex.steady, linkParts, List.mem_cons, List.mem_append, List.mem_map] at part
  rcases part with rfl | (rfl | rfl | ⟨z, inside, rfl⟩) | part
  · exact ((h.slotGap _ (List.mem_append_left _ own)).symm).mono inner
  · exact (first _ (.tail _ (List.mem_map_of_mem mem))).symm.mono inner
  · exact (second _ (List.mem_map_of_mem mem)).symm.mono inner
  · by_cases same : y = z
    · subst same
      region
    · have order : Std.Symm fun a b : Word => Apart (a, 200) (b, 200) := ⟨fun _ _ => Apart.symm⟩
      exact ((List.pairwise_map.mp rest).forall mem inside same).mono inner |>.mono_right
        (.head (by decide))
  · exact (h.failedGap q part _ own).symm.mono inner

/-- The index holds after a store of the status that keeps the flag for a failed block. -/
theorem HeaderIndexAt.flagged (h : HeaderIndexAt p H c I m) {y : Word} (mem : y ∈ I.nodes)
    (stores : Changes [(y + 128#64, 4)] m heap) (null : ¬p.readable 0#64)
    (keep : readLE m (y + 128#64) 4 &&& 32#64 ≠ 0#64 →
      readLE heap (y + 128#64) 4 &&& 32#64 ≠ 0#64) :
    Since H [] [(y + 128#64, 4)] 0 m heap ∧ Frozen p m heap ∧ HeaderIndexAt p H c I heap := by
  have shown := (h.table.nodes y mem).shown
  have own := h.status y mem
  have inner : Part (y + 128#64, 4) (y, 200) := by region
  have node : (y, 200) ∈ tableParts (c + 2528#64) I.array I.buckets I.nodes := by
    simp [tableParts, mem]
  have step : Since H [] [(y + 128#64, 4)] 0 m heap := .changes stores
    (List.forall_mem_singleton.mpr (used_part (h.table.live y mem) inner))
  have same : Frozen p m heap := changes_frozen stores (by simpa using by region)
  refine ⟨step, same, h.renewed step same null (h.changed.since step
    (List.forall_mem_singleton.mpr fun q part => ?_))
    (List.forall_mem_singleton.mpr (h.status_apart mem)) (fun z inside flag => ?_)
    h.changed_apart⟩
  · exact ((h.changedGap q part _ (.tail _ node)).symm).mono inner
  · by_cases eq : z = y
    · subst eq
      exact keep flag
    · have order : Std.Symm fun a b : Word => Apart (a, 200) (b, 200) := ⟨fun _ _ => Apart.symm⟩
      obtain ⟨_, _, rest⟩ := by
        simpa only [tableParts, List.pairwise_cons] using h.table.apart
      have other := (h.table.nodes z inside).shown
      have gap := ((List.pairwise_map.mp rest).forall mem inside (Ne.symm eq)).mono inner
      have copy : Copy m heap (z + 128#64) (z + 128#64) 4 := changes_copy stores
        (List.forall_mem_singleton.mpr (gap.mono_right (by region)))
      rwa [show readLE heap (z + 128#64) 4 = readLE m (z + 128#64) 4 by rv_fact]

/-- The index holds after an insertion into the set of changed entries. -/
theorem HeaderIndexAt.joined {H : Heap (CoreSpend.Data p)} {q : Word × Nat} {k : Word}
    (h : HeaderIndexAt p H c I m)
    (join : Joined p H (c + 2176#64) I.changed I.changedKey k m heap)
    (step : Since H [] (q :: setParts (c + 2176#64) I.changed.list) d m heap)
    (same : Frozen p m heap) (null : ¬p.readable 0#64) (gap : ∀ s ∈ I.parts c, Apart q s) :
    ∃ t key, HeaderIndexAt p H c (I.withChanged t key) heap ∧
      ∀ s ∈ setParts (c + 2176#64) t.list,
        s ∈ setParts (c + 2176#64) I.changed.list ∨ Unused H m s := by
  obtain ⟨t, key, set, which⟩ := join
  have origin (s : Word × Nat) (mem : s ∈ setParts (c + 2176#64) t.list) :
      s ∈ setParts (c + 2176#64) I.changed.list ∨ Unused H m s := by
    rcases which with ⟨_, rfl, _⟩ | ⟨_, _, a, perm, new⟩
    · exact .inl mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact .inl (.head _)
      · obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
        rcases List.mem_cons.mp (perm.mem_iff.mp inside) with rfl | inside
        · exact .inr new
        · exact .inl (.tail _ (List.mem_map.mpr ⟨y, inside, rfl⟩))
  have others (s : Word × Nat) (mem : s ∈ I.others c) : s ∈ I.parts c := by
    simp only [HeaderIndex.others, HeaderIndex.parts, HeaderIndex.tables_eq, List.mem_cons,
      List.mem_append] at mem ⊢
    rcases mem with mem | mem | mem | mem
    · exact .inl mem
    · exact .inr (.inl (.inl mem))
    · exact .inr (.inl (.inr (.inl mem)))
    · exact .inr (.inr mem)
  have steady (s : Word × Nat) (mem : s ∈ I.steady c) : ∃ b ∈ I.others c, Part s b := by
    simp only [HeaderIndex.steady, linkParts, List.mem_cons, List.mem_append, List.mem_map] at mem
    rcases mem with rfl | (rfl | rfl | ⟨z, inside, rfl⟩) | mem
    · exact ⟨_, .head _, .refl⟩
    · exact ⟨_, .tail _ (.head _), .head (by decide)⟩
    · exact ⟨(I.array, 8 * I.buckets), by simp [HeaderIndex.others, tableParts], .refl⟩
    · exact ⟨(z, 200), by simp [HeaderIndex.others, tableParts, inside], .head (by decide)⟩
    · exact ⟨s, by simp [HeaderIndex.others, mem], .refl⟩
  refine ⟨t, key, h.renewed step same null set (fun s mem b part => ?_) (fun y mem flag => ?_)
    fun s mem b part => ?_, origin⟩
  · obtain ⟨b', inside, whole⟩ := steady b part
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (gap b' (others b' inside)).mono_right whole
    · exact (h.changed_apart s mem b' inside).mono_right whole
  · have node : (y, 200) ∈ I.others c := by simp [HeaderIndex.others, tableParts, mem]
    have shown := (h.table.nodes y mem).shown
    have inner : Part (y + 128#64, 4) (y, 200) := by region
    have copy : Copy m heap (y + 128#64) (y + 128#64) 4 :=
      step.copy (used_part (h.table.live y mem) inner) (List.forall_mem_cons.mpr
        ⟨(gap _ (others _ node)).mono_right inner, fun s mem =>
          (h.changed_apart s mem _ node).mono_right inner⟩)
    rwa [show readLE heap (y + 128#64) 4 = readLE m (y + 128#64) 4 by rv_fact]
  · rcases origin s mem with old | new
    · exact h.changed_apart s old b part
    · exact new.apart (h.used b (others b part))

end BtcLean.Impl.ISA.RV64.Chain
