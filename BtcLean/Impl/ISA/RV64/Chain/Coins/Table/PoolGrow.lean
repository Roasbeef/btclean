import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolStep

/-!
# A new chunk of the memory pool of a coin cache

If the unused end is too short, `PoolResource::AllocateChunk` puts it into the list of its size.
Then it asks the allocator for a new chunk and for a node of the list of chunks.

Checked claims:

* `PoolHeld.spare`: the unused end is a free cell.
* `PoolHeld.chunk`: the pool has a new chunk.
* `PoolHeld.link`: the list of chunks has a new node.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {P x : Word} {cells free : List (Word × Nat)}
  {rest c f : Word × Nat} {links chunks T X : List (Word × Nat)} {i j k n o : Nat}
  {m heap : Memory}

/-- The rest of a chunk becomes a free cell. The step has linked it with the old list. -/
theorem PoolHeld.spare {a : Word} (h : PoolHeld p H P cells free (a, 8 * i) links chunks m)
    (pos : 0 < i) (lt : i < 19) (step : Since H [] T k m heap)
    (off : Sparing P cells links chunks [headOf P i, (a, 8 * i)] T)
    (link : readLE heap a 8 = readLE m (headOf P i).1 8)
    (now : readLE heap (headOf P i).1 8 = a) :
    PoolHeld p H P cells ((a, 8 * i) :: free) (a + BitVec.ofNat 64 (8 * i), 0) links chunks
      heap := by
  have two := List.pairwise_cons.mp h.apart
  have gaps : ∀ x ∈ [headOf P i, (a, 8 * i)], ∀ c ∈ free, Apart x c := by
    intro x mem c inside
    rcases List.mem_cons.mp mem with rfl | mem
    · exact h.free_off (by simp [inside]) (part_slice (by omega))
    · rw [List.mem_singleton.mp mem]
      exact two.1 c (by simp [inside])
  have same (o : Nat) (fit : o + 8 ≤ 200) (out : o + 8 ≤ 32) :
      readLE heap (P + BitVec.ofNat 64 o) 8 = readLE m (P + BitVec.ofNat 64 o) 8 := by
    refine h.word_kept step off fit fun x mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact slice_apart (by omega) (by omega)
    · rw [List.mem_singleton.mp mem]
      exact (h.free_off (.head _) (part_slice (by omega))).symm
  refine { h with
    taken := step.owned h.taken
    size := ?_
    lists := fun j lt' => ?_
    sizes := fun c mem => ?_
    whole := rfl
    short := Nat.zero_le _
    inside := ?_
    apart := ?_
    blocks := h.lasting (F := []) step.plain (by simp)
    tail := by rw [same 16 (by omega) (by omega)]; exact h.tail }
  · have := same 0 (by omega) (by omega)
    rw [BitVec.add_zero] at this
    exact this.trans h.size
  · by_cases eq : j = i
    · subst eq
      rw [cellsOf_same]
      refine ⟨now, ?_⟩
      have old := h.lists j lt
      have gone (y : Word) (inside : y ∈ cellsOf free (8 * j)) : Copy m heap y y 8 := by
        have mine := mem_cells.mp inside
        have le : 8 ≤ 8 * j := by omega
        exact h.kept step off (c := (y, 8 * j)) (q := (y, 8)) (by simp [mine]) (Part.head le)
          fun x mem => (gaps x mem _ mine).mono_right (Part.head le)
      cases list : cellsOf free (8 * j) with
      | nil =>
        rw [list] at old
        exact link.trans old
      | cons y ys =>
        rw [list] at old gone
        exact ⟨link.trans old.1, old.2.copied (gone y (.head _)) fun z inside =>
          gone z (.tail _ inside)⟩
    · rw [cellsOf_other (by dsimp only; omega)]
      refine h.list_kept step off lt' (fun x mem => ?_) fun c inside _ le x mem =>
        (gaps x mem c inside).mono_right (Part.head le)
      rcases List.mem_cons.mp mem with rfl | mem
      · exact heads_apart lt lt' (Ne.symm eq)
      · rw [List.mem_singleton.mp mem]
        exact (h.free_off (.head _) (part_slice (by omega))).symm
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨i, pos, lt, rfl⟩
    · exact h.sizes c mem
  · intro c mem
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨f, inside, piece⟩ := h.inside _ (.head _)
      exact ⟨f, inside, piece.slice (by omega) (by omega)⟩
    · exact h.inside c mem
  · exact List.pairwise_cons.mpr ⟨fun c _ => apart_none, h.apart⟩

/-- A new chunk. The rest of the old one is empty or lost. -/
theorem PoolHeld.chunk {a : Word} (h : PoolHeld p H P cells free rest links chunks m)
    (step : Since H [] T k m heap)
    (off : Sparing P cells links chunks [(P + 184#64, 16)] T)
    (own : Owned p.readable p.writable 8 (a, 262144)) (live : H.block heap a 262144)
    (nonzero : a ≠ 0#64) (new : Unused H m (a, 262144)) :
    PoolHeld p H P cells free (a, 262144) links ((a, 262144) :: chunks) heap := by
  have same (o : Nat) (out : o + 8 ≤ 32) :
      readLE heap (P + BitVec.ofNat 64 o) 8 = readLE m (P + BitVec.ofNat 64 o) 8 := by
    refine h.word_kept step off (by omega) ?_
    simp only [List.forall_mem_singleton]
    exact slice_apart (by omega) (by omega)
  have order : (poolParts P links ((a, 262144) :: chunks)).Perm
      ((a, 262144) :: poolParts P links chunks) :=
    (List.Perm.cons _ List.perm_middle).trans (.swap _ _ _)
  refine { h with
    taken := step.owned h.taken
    size := ?_
    lists := h.lists_kept step off ?_ ?_
    whole := by simp
    short := le_refl _
    inside := ?_
    apart := List.pairwise_cons.mpr ⟨fun c mem => ?_, (List.pairwise_cons.mp h.apart).2⟩
    blocks := ?_
    tail := by rw [same 16 (by omega)]; exact h.tail
    parts := (order.pairwise_iff fun gap => gap.symm).mpr (List.pairwise_cons.mpr
      ⟨fun f mem => ?_, h.parts⟩) }
  · have := same 0 (by omega)
    rw [BitVec.add_zero] at this
    exact this.trans h.size
  · simp only [List.forall_mem_singleton]
    exact fun c mem => h.free_off (by simp [mem]) (part_slice (by omega))
  · simp only [List.forall_mem_singleton]
    exact fun j lt => slice_apart (by omega) (by omega)
  · intro c mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, .head _, 0, rfl, by simp, by simp⟩
    · obtain ⟨f, inside, piece⟩ := h.inside c (.tail _ mem)
      exact ⟨f, .tail _ inside, piece⟩
  · exact new.apart (h.cell (.tail _ mem)).2
  · intro f mem
    rcases List.mem_cons.mp (List.perm_middle.mem_iff.mp mem) with rfl | mem
    · exact ⟨own, live, nonzero, by simp⟩
    · exact h.lasting (F := []) step.plain (by simp) f mem
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact new.apart h.taken
    · exact new.apart (H.inside _ _ _ (h.blocks f mem).2.1)

/-- The list of the chunks has a new node at its end. -/
theorem PoolHeld.link {a : Word} (h : PoolHeld p H P cells free rest links chunks m)
    (step : Since H [] T k m heap)
    (off : Sparing P cells links chunks ((P + 8#64, 24) :: (P + 184#64, 16) :: links) T)
    (own : Owned p.readable p.writable 8 (a, 24)) (live : H.block heap a 24)
    (nonzero : a ≠ 0#64) (new : Unused H m (a, 24))
    (last : readLE heap (P + 16#64) 8 = a) :
    PoolHeld p H P cells free rest ((a, 24) :: links) chunks heap := by
  have beside {c : Word × Nat} (mem : c ∈ rest :: (free ++ cells)) :
      ∀ x ∈ (P + 8#64, 24) :: (P + 184#64, 16) :: links, Apart x c := by
    intro x inside
    rcases List.mem_cons.mp inside with rfl | inside
    · exact h.free_off mem (part_slice (o := 8) (by omega))
    rcases List.mem_cons.mp inside with rfl | inside
    · exact h.free_off mem (part_slice (o := 184) (by omega))
    · exact h.beside mem x (.tail _ inside)
  have object (q : Word × Nat) (part : Part q (P, 200)) (one : Apart (P + 8#64, 24) q)
      (two : Apart (P + 184#64, 16) q) :
      ∀ x ∈ (P + 8#64, 24) :: (P + 184#64, 16) :: links, Apart x q := by
    intro x inside
    rcases List.mem_cons.mp inside with rfl | inside
    · exact one
    rcases List.mem_cons.mp inside with rfl | inside
    · exact two
    · exact ((List.pairwise_cons.mp h.parts).1 x
        (List.mem_append_left _ inside)).symm.mono_right part
  have order : (poolParts P ((a, 24) :: links) chunks).Perm
      ((a, 24) :: poolParts P links chunks) := .swap _ _ _
  refine { h with
    taken := step.owned h.taken
    size := h.size_kept step off (object _ (part_slice (by omega)) ?_ ?_)
    lists := h.lists_kept step off (fun x inside c mem => beside (by simp [mem]) x inside)
      fun x inside j lt => object _ (part_slice (by omega)) ?_ ?_ x inside
    blocks := ?_
    tail := .inr (by rw [last]; exact .head _)
    parts := (order.pairwise_iff fun gap => gap.symm).mpr (List.pairwise_cons.mpr
      ⟨fun f mem => ?_, h.parts⟩) }
  · exact slice_apart (o := 0) (q := 8) (by omega) (by omega)
  · exact slice_apart (o := 0) (q := 184) (by omega) (by omega)
  · exact (slice_apart (o := 8) (k := 24) (by omega) (by omega)).symm
  · exact slice_apart (q := 184) (by omega) (by omega)
  · intro f mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨own, live, nonzero, by simp⟩
    · exact h.lasting (F := []) step.plain (by simp) f mem
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact new.apart h.taken
    · exact new.apart (H.inside _ _ _ (h.blocks f mem).2.1)

end BtcLean.Impl.ISA.RV64.Chain
