import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolStep

/-!
# Cells of the memory pool of a coin cache

`PoolResource::Allocate` takes a free cell of the size, or it cuts a cell off the unused end of
the last chunk. `PoolResource::Deallocate` puts a cell in front of the list of its size.

Checked claims:

* `PoolAt.pop`: a free cell is in use.
* `PoolAt.cut`: the start of the unused end is a cell in use.
* `PoolAt.push`: a cell in use is free.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {P x : Word} {cells free : List (Word × Nat)}
  {rest c f : Word × Nat} {links chunks T X : List (Word × Nat)} {i j k n o : Nat}
  {m heap : Memory}

/-- The first cell of a list that is not empty. -/
theorem PoolHeld.first (h : PoolHeld p H P cells free rest links chunks m) (lt : i < 19)
    (first : readLE m (headOf P i).1 8 = x) (some : x ≠ 0#64) :
    ∃ xs, cellsOf free (8 * i) = x :: xs := by
  have list := h.lists i lt
  cases eq : cellsOf free (8 * i) with
  | nil =>
    rw [eq] at list
    exact absurd (first.symm.trans list) some
  | cons y ys =>
    rw [eq] at list
    exact ⟨ys, by rw [← first, ← list.1]⟩

/-- A free cell gets in use. The step has written its successor to the head of the list. -/
theorem PoolAt.pop (h : PoolAt p H P cells free rest links chunks m) (lt : i < 19)
    (first : readLE m (headOf P i).1 8 = x) (some : x ≠ 0#64) (step : Since H [] T k m heap)
    (off : Sparing P cells links chunks [headOf P i] T)
    (now : readLE heap (headOf P i).1 8 = readLE m x 8) :
    (x, 8 * i) ∈ free ∧
      PoolAt p H P ((x, 8 * i) :: cells) (free.erase (x, 8 * i)) rest links chunks heap := by
  obtain ⟨xs, list⟩ := h.first lt first some
  have mem : (x, 8 * i) ∈ free := mem_cells.mp (by rw [list]; exact .head _)
  have order : (rest :: (free.erase (x, 8 * i) ++ (x, 8 * i) :: cells)).Perm
      (rest :: (free ++ cells)) := by
    refine .cons _ (List.perm_middle.trans ?_)
    exact (List.perm_cons_erase mem).symm.append_right cells
  have old := h.lists i lt
  rw [list] at old
  refine ⟨mem, { h with
    taken := step.owned h.taken
    size := ?_
    lists := fun j lt' => ?_
    sizes := fun c inside => h.sizes c (List.mem_of_mem_erase inside)
    inside := fun c inside => h.inside c (order.mem_iff.mp inside)
    apart := (order.pairwise_iff fun gap => gap.symm).mpr h.apart
    blocks := h.lasting (F := []) step.plain (by simp)
    tail := ?_
    start := ?_
    stop := ?_ }⟩
  · refine h.size_kept step off fun y at_ => ?_
    rw [List.mem_singleton.mp at_]
    exact slice_apart (by omega) (by omega)
  · by_cases eq : j = i
    · subst eq
      rw [cellsOf_erase list]
      have gone (y : Word) (inside : y ∈ xs) : Copy m heap y y 8 := by
        have mine : (y, 8 * j) ∈ free := mem_cells.mp (by rw [list]; exact .tail _ inside)
        obtain ⟨l, pos, -, eq⟩ := h.sizes _ mine
        have le : 8 ≤ 8 * j := by dsimp only at eq; omega
        refine h.kept step off (c := (y, 8 * j)) (q := (y, 8)) (by simp [mine]) (Part.head le) ?_
        simpa using (h.free_off (by simp [mine]) (part_slice (by omega))).mono_right (Part.head le)
      cases xs with
      | nil => exact now.trans old.2
      | cons y ys => exact ⟨now.trans old.2.1, old.2.2.copied (gone y (.head _)) fun z inside =>
          gone z (.tail _ inside)⟩
    · rw [cellsOf_erase_other (by dsimp only; omega)]
      refine h.list_kept step off lt' (by simpa using heads_apart lt lt' (Ne.symm eq)) ?_
      intro c inside _ le y at_
      rw [List.mem_singleton.mp at_]
      exact (h.free_off (by simp [inside]) (part_slice (by omega))).mono_right (Part.head le)
  · rw [h.word_kept step off (o := 16) (by omega)
      (by simpa only [List.forall_mem_singleton] using slice_apart (by omega) (by omega))]
    exact h.tail
  · exact (h.word_kept step off (o := 184) (by omega)
      (by simpa only [List.forall_mem_singleton] using (slice_apart (by omega) (by
      omega)).symm)).trans h.start
  · exact (h.word_kept step off (o := 192) (by omega)
      (by simpa only [List.forall_mem_singleton] using (slice_apart (by omega) (by
      omega)).symm)).trans h.stop

/-- The start of the unused end gets in use. -/
theorem PoolAt.cut {a : Word} (h : PoolAt p H P cells free (a, n) links chunks m)
    (fit : j ≤ n) (whole : j % 8 = 0) (step : Since H [] T k m heap)
    (off : Sparing P cells links chunks [(P + 184#64, 8)] T)
    (now : readLE heap (P + 184#64) 8 = a + BitVec.ofNat 64 j) :
    PoolAt p H P ((a, j) :: cells) free (a + BitVec.ofNat 64 j, n - j) links chunks heap := by
  have wholes := h.whole
  have small : n ≤ 2 ^ 64 := by
    have := (h.cell (.head _)).1.read.1
    dsimp only at this
    omega
  have order : ((a + BitVec.ofNat 64 j, n - j) :: (free ++ (a, j) :: cells)).Perm
      ((a + BitVec.ofNat 64 j, n - j) :: (a, j) :: (free ++ cells)) :=
    .cons _ List.perm_middle
  have two := List.pairwise_cons.mp h.apart
  have one : Part (a, j) (a, n) := Part.head fit
  have rear : Part (a + BitVec.ofNat 64 j, n - j) (a, n) := part_slice (by omega)
  have same (o : Nat) (fit : o + 8 ≤ 200) (out : o + 8 ≤ 184 ∨ 192 ≤ o) :
      readLE heap (P + BitVec.ofNat 64 o) 8 = readLE m (P + BitVec.ofNat 64 o) 8 := by
    refine h.word_kept step off fit ?_
    simp only [List.forall_mem_singleton]
    rcases out with out | out
    · exact slice_apart out (by omega)
    · exact (slice_apart out (by omega)).symm
  refine { h with
    taken := step.owned h.taken
    size := ?_
    lists := h.lists_kept step off ?_ ?_
    whole := by dsimp only at wholes ⊢; omega
    short := (Nat.sub_le _ _).trans h.short
    inside := ?_
    apart := (order.pairwise_iff fun gap => gap.symm).mpr ?_
    blocks := h.lasting (F := []) step.plain (by simp)
    tail := by rw [same 16 (by omega) (by omega)]; exact h.tail
    start := now
    stop := ?_ }
  · have := same 0 (by omega) (by omega)
    rw [BitVec.add_zero] at this
    exact this.trans h.size
  · simp only [List.forall_mem_singleton]
    exact fun c mem => h.free_off (by simp [mem]) (part_slice (by omega))
  · simp only [List.forall_mem_singleton]
    exact fun j lt => slice_apart (by omega) (by omega)
  · intro c mem
    obtain ⟨f, inside, piece⟩ := h.inside _ (.head _)
    rcases List.mem_cons.mp (order.mem_iff.mp mem) with rfl | mem
    · exact ⟨f, inside, piece.slice whole (by omega)⟩
    · rcases List.mem_cons.mp mem with rfl | mem
      · have := piece.slice (o := 0) (k := j) rfl (by omega)
        rw [BitVec.add_zero] at this
        exact ⟨f, inside, this⟩
      · exact h.inside c (.tail _ mem)
  · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr
      ⟨fun c mem => (two.1 c mem).mono one, two.2⟩⟩
    intro c mem
    rcases List.mem_cons.mp mem with rfl | mem
    · have := slice_apart (a := a) (o := 0) (k := j) (q := j) (j := n - j) (by omega) (by omega)
      rwa [BitVec.add_zero] at this
    · exact (two.1 c mem).mono rear
  · refine (same 192 (by omega) (by omega)).trans (h.stop.trans ?_)
    dsimp only
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' fit]

/-- A cell in use goes back to its list. The step has linked it with the old list. -/
theorem PoolAt.push (h : PoolAt p H P ((x, 8 * i) :: cells) free rest links chunks m)
    (pos : 0 < i) (lt : i < 19) (step : Since H [] T k m heap)
    (off : Sparing P ((x, 8 * i) :: cells) links chunks [headOf P i] T)
    (link : readLE heap x 8 = readLE m (headOf P i).1 8)
    (now : readLE heap (headOf P i).1 8 = x) :
    PoolAt p H P cells ((x, 8 * i) :: free) rest links chunks heap := by
  have order : (rest :: ((x, 8 * i) :: free ++ cells)).Perm
      (rest :: (free ++ (x, 8 * i) :: cells)) := .cons _ List.perm_middle.symm
  have same (o : Nat) (fit : o + 8 ≤ 200) (out : o + 8 ≤ 32 ∨ 184 ≤ o) :
      readLE heap (P + BitVec.ofNat 64 o) 8 = readLE m (P + BitVec.ofNat 64 o) 8 := by
    refine h.word_kept step off fit ?_
    simp only [List.forall_mem_singleton]
    rcases out with out | out
    · exact slice_apart (by omega) (by omega)
    · exact (slice_apart (by omega) (by omega)).symm
  have gone (y : Word × Nat) (mine : y ∈ free) (le : 8 ≤ y.2) : Copy m heap y.1 y.1 8 := by
    refine h.kept step off (c := y) (q := (y.1, 8)) (by simp [mine]) (Part.head le) ?_
    simp only [List.forall_mem_singleton]
    exact (h.free_off (by simp [mine]) (part_slice (by omega))).mono_right (Part.head le)
  refine { h with
    taken := step.owned h.taken
    size := ?_
    lists := fun j lt' => ?_
    sizes := fun c mem => ?_
    inside := fun c mem => h.inside c (order.mem_iff.mp mem)
    apart := (order.pairwise_iff fun gap => gap.symm).mpr h.apart
    blocks := h.lasting (F := []) step.plain (by simp)
    tail := by rw [same 16 (by omega) (by omega)]; exact h.tail
    start := (same 184 (by omega) (by omega)).trans h.start
    stop := (same 192 (by omega) (by omega)).trans h.stop }
  · have := same 0 (by omega) (by omega)
    rw [BitVec.add_zero] at this
    exact this.trans h.size
  · by_cases eq : j = i
    · subst eq
      rw [cellsOf_same]
      refine ⟨now, ?_⟩
      have old := h.lists j lt
      have gone (y : Word) (inside : y ∈ cellsOf free (8 * j)) : Copy m heap y y 8 :=
        gone _ (mem_cells.mp inside) (by dsimp only; omega)
      cases list : cellsOf free (8 * j) with
      | nil =>
        rw [list] at old
        exact link.trans old
      | cons y ys =>
        rw [list] at old gone
        exact ⟨link.trans old.1, old.2.copied (gone y (.head _)) fun z inside =>
          gone z (.tail _ inside)⟩
    · rw [cellsOf_other (by dsimp only; omega)]
      refine h.list_kept step off lt' ?_ fun c inside _ le => ?_
      · simp only [List.forall_mem_singleton]
        exact heads_apart lt lt' (Ne.symm eq)
      · simp only [List.forall_mem_singleton]
        exact (h.free_off (by simp [inside]) (part_slice (by omega))).mono_right (Part.head le)
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨i, pos, lt, rfl⟩
    · exact h.sizes c mem

end BtcLean.Impl.ISA.RV64.Chain
