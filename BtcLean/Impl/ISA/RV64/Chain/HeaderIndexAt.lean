import BtcLean.Impl.ISA.RV64.Chain.HeaderIndex

/-!
  # The index of all headers in the memory of Core on RV64

  Checked claims:
  * `HeaderIndexAt.used`: the program uses the memory of the index.
  * `HeaderIndexAt.since`: the index survives a step that does not touch its memory.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The index `I` in the memory `m` of the program. The `ChainstateManager` is at `c`. The
program does not write the fields of an entry any more, apart from the status and the
download data. -/
structure HeaderIndexAt (p : Permissions) {ok : Word → Prop} (H : Heap ok) (c : Word)
    (I : HeaderIndex) (m : Memory) : Prop where
  /-- The table. -/
  table : TableAt p H (c + 2528#64) I.array I.buckets I.nodes I.name m
  /-- The entries. -/
  entries : ∀ y ∈ I.nodes, BranchAt p (I.branch y) m
  /-- The entry of the previous header is in a node. -/
  closed : ∀ y ∈ I.nodes, ∀ e ∈ I.below y, ∃ z ∈ I.nodes, e.1 = z + 40#64
  /-- A branch is shorter than the number of nodes. -/
  low : ∀ y ∈ I.nodes, (I.below y).length < I.nodes.length
  /-- The program may write the status of an entry. -/
  status : ∀ y ∈ I.nodes, Owned p.readable p.writable 4 (y + 128#64, 4)
  /-- The set of changed entries. -/
  changed : PointersAt p H (c + 2176#64) I.changed I.changedKey m
  /-- The set of failed entries. -/
  failed : PointersAt p H (c + 3272#64) I.failed I.failedKey m
  /-- A failed entry is in a node, and its status has the flag for a failed block. -/
  marked : ∀ s ∈ I.failed.list, ∃ y ∈ I.nodes, I.failedKey s = y + 40#64 ∧
    readLE m (y + 128#64) 4 &&& 32#64 ≠ 0#64
  /-- The program may write the pointer to the best entry. -/
  slot : Owned p.readable p.writable 8 (c + 3312#64, 8)
  /-- The pointer is in use. -/
  slotTaken : H.Owned m (c + 3312#64) 8
  /-- The best entry. -/
  slotValue : readLE m (c + 3312#64) 8 = I.best
  /-- Its work, if there is such an entry. -/
  bestWork : I.best ≠ 0#64 → Given p 4 (I.best + 40#64, 32)
  /-- The set of changed entries is apart from the table. -/
  changedGap : ∀ s ∈ setParts (c + 2176#64) I.changed.list,
    ∀ q ∈ (c + 2528#64, 56) :: tableParts (c + 2528#64) I.array I.buckets I.nodes, Apart s q
  /-- The set of failed entries is apart from both. -/
  failedGap : ∀ s ∈ I.failures c, ∀ q ∈ I.tables c, Apart s q
  /-- The pointer is apart from the rest. -/
  slotGap : ∀ q ∈ I.tables c ++ I.failures c, Apart (c + 3312#64, 8) q

variable {p : Permissions} {ok : Word → Prop} {H : Heap ok} {c : Word} {I : HeaderIndex}
  {m heap : Memory}

/-- The places of the table and of the set of changed entries. -/
theorem HeaderIndex.tables_eq (I : HeaderIndex) (c : Word) : I.tables c =
    (c + 2528#64, 56) :: (tableParts (c + 2528#64) I.array I.buckets I.nodes ++
      setParts (c + 2176#64) I.changed.list) := by
  rw [HeaderIndex.tables, indexParts, show c + 2048#64 + 480#64 = c + 2528#64 by
    rw [BitVec.add_assoc]; rfl, show c + 2048#64 + 128#64 = c + 2176#64 by
    rw [BitVec.add_assoc]; rfl]

/-- A part of the table belongs to the index. -/
theorem HeaderIndex.table_part {q : Word × Nat}
    (mem : q ∈ tableParts (c + 2528#64) I.array I.buckets I.nodes) : q ∈ I.parts c := by
  rw [HeaderIndex.parts, I.tables_eq]
  exact .tail _ (List.mem_append_left _ (.tail _ (List.mem_append_left _ mem)))

/-- A part of the set of changed entries belongs to the index. -/
theorem HeaderIndex.changed_part {q : Word × Nat}
    (mem : q ∈ setParts (c + 2176#64) I.changed.list) : q ∈ I.parts c := by
  rw [HeaderIndex.parts, I.tables_eq]
  exact .tail _ (List.mem_append_left _ (.tail _ (List.mem_append_right _ mem)))

/-- A part of the set of failed entries belongs to the index. -/
theorem HeaderIndex.failed_part {q : Word × Nat} (mem : q ∈ I.failures c) : q ∈ I.parts c :=
  .tail _ (List.mem_append_right _ mem)

/-- The program uses the memory of the index. -/
theorem HeaderIndexAt.used (h : HeaderIndexAt p H c I m) :
    ∀ q ∈ I.parts c, H.Owned m q.1 q.2 := by
  intro q mem
  rw [HeaderIndex.parts, I.tables_eq] at mem
  simp only [HeaderIndex.failures, List.mem_cons, List.mem_append] at mem
  rcases mem with rfl | (rfl | mem | mem) | mem
  · exact h.slotTaken
  · exact h.table.taken
  · exact h.table.used q mem
  · exact h.changed.used q mem
  · exact h.failed.used q mem

/-- The index survives a step that does not touch its memory. -/
theorem HeaderIndexAt.since {S : List (Word × Nat)} {d : Nat} (h : HeaderIndexAt p H c I m)
    (step : Since H [] S d m heap) (same : Frozen p m heap) (null : ¬p.readable 0#64)
    (gap : ∀ s ∈ S, ∀ q ∈ I.parts c, Apart s q) : HeaderIndexAt p H c I heap := by
  have copy (q : Word × Nat) (mem : q ∈ I.parts c) : Copy m heap q.1 q.1 q.2 :=
    step.copy (h.used q mem) fun s inside => gap s inside q mem
  refine { h with
    table := h.table.since step same null fun s mem q inside => gap s mem q (I.table_part inside)
    entries := fun y mem => (h.entries y mem).frozen same
    changed := h.changed.since step fun s mem q inside => gap s mem q
      (I.changed_part inside)
    failed := h.failed.since step fun s mem q inside => gap s mem q (I.failed_part inside)
    marked := fun s mem => ?_
    slotTaken := step.owned h.slotTaken
    slotValue := ?_ }
  · obtain ⟨y, inside, key, flag⟩ := h.marked s mem
    refine ⟨y, inside, key, ?_⟩
    have node : Copy m heap y y 200 := copy (y, 200) (I.table_part (by
      simp [tableParts, inside]))
    rwa [show readLE heap (y + 128#64) 4 = readLE m (y + 128#64) 4 by rv_fact]
  · have pointer : Copy m heap (c + 3312#64) (c + 3312#64) 8 :=
      step.copy h.slotTaken fun s mem => gap s mem _ (.head _)
    have value := h.slotValue
    rv_fact

end BtcLean.Impl.ISA.RV64.Chain
