import BtcLean.Impl.ISA.RV64.Chain.Go.Resume
import BtcLean.Impl.ISA.RV64.Decode.ChunkList
import BtcLean.Impl.ISA.RV64.Decode.SliceWords
import BtcLean.Impl.ISA.RV64.Decode.StepPool

/-!
  # The script buffer in the loops of btcd's transaction reader

  The loops of the reader call functions that take bytes from the script buffer. All
  parts of the buffer form a pool with the ranges `W` of other objects. A call uses
  the array and the free part, and it keeps the rest.

  Checked claims:

  * `ArenaOwn.now`, `ArenaOwn.rest`: the ranges of a call.
  * `ArenaOwn.next`: the script buffer after the call.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The bytes in use and the headers of the chunks. -/
def Arena.kept (s : Arena) : List (Word × Nat) :=
  (s.data, s.off) :: (s.chunks.getLast?.toList.map fun c => (c.box, 24)) ++
    chunkRanges s.chunks.dropLast

/-- The ranges that a call can write. -/
def Arena.open (s : Arena) : List (Word × Nat) := [(s.array, 8 * s.room), s.free]

/-- The headers of all chunks and the bytes of the older chunks. -/
def Arena.older (s : Arena) : List (Word × Nat) :=
  (s.chunks.getLast?.toList.map fun c => (c.box, 24)) ++ chunkRanges s.chunks.dropLast

/-- The parts of the script buffer in a list with other ranges. -/
theorem parts_eq (s : Arena) (W : List (Word × Nat)) : s.open ++ (s.kept ++ W) =
    (s.array, 8 * s.room) :: s.free :: (s.data, s.off) :: (s.older ++ W) := rfl

/-- A function with the ranges `ks` owns the script buffer `s` at `a` and the
ranges `W`. -/
structure ArenaOwn (G : Program) (S : Given) (A : Activation) (sp : Word)
    (ks W : List (Word × Nat)) (heap : Memory) (a : Word) (s : Arena) : Prop where
  /-- The structure. -/
  at_ : ArenaAt G heap a s
  /-- The chunks have their classes. -/
  chunks : ∀ c ∈ s.chunks, ∃ i, ChunkAt G heap c i
  /-- All ranges are a pool. -/
  pool : Pool G S A sp ks (s.open ++ (s.kept ++ W)) heap
  /-- They do not meet. -/
  pairs : (s.open ++ (s.kept ++ W)).Pairwise Apart

variable {G : Program} {S : Given} {A : Activation} {sp : Word}
  {depth k k' : Nat} {ks W new new' : List (Word × Nat)}
  {m heap : Memory} {a p : Word} {s t : Arena} {n cost : Nat}

/-- A call can use the array and the free part. -/
theorem ArenaOwn.now (h : ArenaOwn G S A sp ks W m a s) (now : Now G S A sp depth ks ks new k m) :
    Now G S A sp depth (ks ++ s.open) (ks ++ s.open) new k m := now.with_pool h.pool.split.1

/-- It keeps the other ranges. -/
theorem ArenaOwn.rest (h : ArenaOwn G S A sp ks W m a s) :
    Pool G S A sp (ks ++ s.open) (s.kept ++ W) m :=
  h.pool.split.2.more fun t mem q at_ =>
    ((List.pairwise_append.mp h.pairs).2.2 q at_ t mem).symm

/-- The bytes of the current chunk are in use or free. -/
theorem hits_split {d x : Word} {o n : Nat} (hit : Hits (d, n) x) :
    Hits (d + BitVec.ofNat 64 o, n - o) x ∨ Hits (d, o) x := by
  by_cases low : (x - d).toNat < o
  · exact .inr low
  · refine .inl ?_
    unfold Hits at *
    dsimp only at *
    bv_omega

/-- The current chunk as a whole. -/
theorem pairs_merge {d : Word} {o n : Nat} {L : List (Word × Nat)}
    (h : ((d + BitVec.ofNat 64 o, n - o) :: (d, o) :: L).Pairwise Apart) :
    ((d, n) :: L).Pairwise Apart := by
  obtain ⟨one, two⟩ := List.pairwise_cons.mp h
  obtain ⟨three, four⟩ := List.pairwise_cons.mp two
  refine List.pairwise_cons.mpr ⟨fun q mem x hit other => ?_, four⟩
  exact (hits_split hit).elim (fun hit => one q (.tail _ mem) x hit other)
    fun hit => three q mem x hit other

/-- The current chunk is the last one. -/
theorem ArenaAt.shape (h : ArenaAt G m a s) : (s.chunks = [] ∧ s.size = 0) ∨
    ∃ front b, s.chunks = front ++ [⟨b, s.data, s.size⟩] := by
  refine h.last.imp id fun ⟨b, last⟩ => ?_
  obtain ⟨front, eq⟩ := List.getLast?_eq_some_iff.mp last
  exact ⟨front, b, eq⟩

/-- All chunks are apart, also from the other ranges. -/
theorem ArenaOwn.whole (h : ArenaOwn G S A sp ks W m a s) :
    (chunkRanges s.chunks ++ W).Pairwise Apart := by
  have pairs := (List.pairwise_append.mp h.pairs).2.1
  have all := h.pairs
  rcases h.at_.shape with ⟨none, _⟩ | ⟨front, b, eq⟩
  · rw [none]
    unfold Arena.kept at pairs
    rw [none] at pairs
    exact (List.pairwise_cons.mp pairs).2
  · unfold Arena.open Arena.kept Arena.free at all
    rw [eq] at all ⊢
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.toList_some,
      List.map_cons, List.map_nil, List.dropLast_concat, List.cons_append, List.nil_append] at all
    have merged := pairs_merge (List.pairwise_cons.mp all).2
    rw [ranges_append, List.append_assoc]
    refine (List.Perm.pairwise_iff (fun h => h.symm) ?_).mp merged
    exact (List.Perm.swap _ _ _).trans
      (List.perm_append_comm_assoc (chunkRanges front) [(b, 24), (s.data, s.size)] W).symm

/-- The header of each chunk is one of the kept ranges. -/
theorem box_kept {c : Chunk} (mem : c ∈ s.chunks) : (c.box, 24) ∈ s.kept := by
  unfold Arena.kept
  obtain none | ⟨front, last, eq⟩ := List.eq_nil_or_concat s.chunks
  · rw [none] at mem
    cases mem
  · rw [List.concat_eq_append] at eq
    rw [eq] at mem ⊢
    rcases List.mem_append.mp mem with mem | mem
    · refine List.mem_append_right _ ?_
      rw [List.dropLast_concat]
      exact List.mem_flatMap.mpr ⟨c, mem, .head _⟩
    · obtain rfl := List.mem_singleton.mp mem
      simp

/-- The caller keeps the script buffer with stores to its own ranges. -/
theorem ArenaOwn.stores (h : ArenaOwn G S A sp ks W m a s)
    (now : Now G S A sp depth ks ks new k m) (stores : Changes ks m heap)
    (self : Same (a, 72) m heap) : ArenaOwn G S A sp ks W heap a s where
  at_ := h.at_.same self (h.pool.same (fun q mem => ⟨q, mem, fun _ => id⟩) stores _ (.head _))
  chunks c mem := by
    obtain ⟨i, chunk⟩ := h.chunks c mem
    refine ⟨i, chunk.same (h.pool.same (fun q mem => ⟨q, mem, fun _ => id⟩) stores _ ?_)⟩
    exact List.mem_append_right _ (List.mem_append_left _ (box_kept mem))
  pool := h.pool.stores now.able stores
  pairs := h.pairs

/-- The memory of all chunks is free, in use or one of the headers. -/
theorem ranges_kept (h : ArenaAt G m a s) {q : Word × Nat} (mem : q ∈ chunkRanges s.chunks)
    {x : Word} (hit : Hits q x) : ∃ u ∈ s.free :: s.kept, Hits u x := by
  rcases h.shape with ⟨none, _⟩ | ⟨front, b, eq⟩
  · rw [none] at mem
    cases mem
  rw [eq, ranges_append] at mem
  rcases List.mem_append.mp mem with mem | mem
  · refine ⟨q, .tail _ (List.mem_append_right _ ?_), hit⟩
    rwa [eq, List.dropLast_concat]
  rcases List.mem_cons.mp mem with rfl | mem
  · refine ⟨_, .tail _ (box_kept (c := ⟨b, s.data, s.size⟩) ?_), hit⟩
    simp [eq]
  obtain rfl := List.mem_singleton.mp mem
  exact (hits_split (o := s.off) hit).elim (fun hit => ⟨s.free, .head _, hit⟩)
    fun hit => ⟨(s.data, s.off), .tail _ (.head _), hit⟩

/-- The kept ranges are part of the memory of all chunks. -/
theorem kept_ranges (h : ArenaAt G m a s) {q : Word × Nat} (mem : q ∈ s.kept)
    {x : Word} (hit : Hits q x) : ∃ u ∈ chunkRanges s.chunks, Hits u x := by
  rcases h.shape with ⟨none, zero⟩ | ⟨front, b, eq⟩
  · unfold Arena.kept at mem
    rw [none] at mem
    obtain rfl := List.mem_singleton.mp mem
    have := h.inside
    rw [zero, Nat.le_zero] at this
    rw [this] at hit
    exact absurd hit (Nat.not_lt_zero _)
  have last : (s.data, s.size) ∈ chunkRanges s.chunks ∧ (b, 24) ∈ chunkRanges s.chunks := by
    rw [eq, ranges_append]
    exact ⟨List.mem_append_right _ (.tail _ (.head _)), List.mem_append_right _ (.head _)⟩
  unfold Arena.kept at mem
  rw [eq] at mem
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.toList_some,
      List.map_cons, List.map_nil, List.dropLast_concat, List.cons_append, List.nil_append] at mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨_, last.1, Nat.lt_of_lt_of_le hit h.inside⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨_, last.2, hit⟩
  · exact ⟨q, by rw [eq, ranges_append]; exact List.mem_append_left _ mem, hit⟩

/-- The script buffer after a call. -/
theorem ArenaOwn.next (h : ArenaOwn G S A sp ks W m a s)
    (was : Now G S A sp depth (ks ++ s.open) (ks ++ s.open) new k m)
    (now : Now G S A sp depth (ks ++ s.open) (ks ++ s.open) new' k' heap)
    (step : ArenaStep G m heap a s t p n cost) (fresh : Fresh G m heap [s.free] (p, n))
    (rest : Pool G S A sp (ks ++ s.open) (s.kept ++ W) heap)
    (same : ∀ q ∈ s.kept ++ W, Same q m heap) : ArenaOwn G S A sp ks W heap a t ∧
      (∀ q ∈ s.kept, ∀ x, Hits q x → ∃ u ∈ t.kept, Hits u x) ∧
        ∀ x, Hits (p, n) x → ∃ u ∈ t.kept, Hits u x := by
  have left : Covered ks (ks ++ s.open) :=
    fun q mem => ⟨q, List.mem_append_left _ mem, fun _ => id⟩
  have right : Covered s.open (ks ++ s.open) :=
    fun q mem => ⟨q, List.mem_append_right _ mem, fun _ => id⟩
  have array : Away (s.array, 8 * s.room) ks := h.pool.away _ (by simp [Arena.open])
  have free : Away s.free ks := h.pool.away _ (by simp [Arena.open])
  have mine : Pool G S A sp ks (s.open ++ (s.kept ++ W)) heap :=
    (now.aside right right fun q mem => h.pool.away _ (List.mem_append_left _ mem)).join
      (rest.less left)
  have hold := step.hold fresh was now right right right right left array free
  have pool := mine.join hold
  rcases step.place with ⟨rfl, place⟩ |
    ⟨c, i, new, more, start, len, off, rfl, slots, three, four⟩
  · obtain ⟨a₁, all⟩ := List.pairwise_cons.mp h.pairs
    obtain ⟨f₁, all⟩ := List.pairwise_cons.mp all
    obtain ⟨u₁, all⟩ := List.pairwise_cons.mp all
    have size := step.at_.size_le
    have inside := step.at_.inside
    unfold arenaLimit at size
    dsimp only at size inside
    have sub : Part (s.data + BitVec.ofNat 64 (s.off + n), s.size - (s.off + n)) s.free :=
      fun x hit => by
        unfold Hits Arena.free at *
        dsimp only at *
        bv_omega
    have split x (hit : Hits (s.data, s.off + n) x) : Hits s.free x ∨ Hits (s.data, s.off) x :=
      (hits_split (o := s.off) hit).imp (fun hit => by
        unfold Hits Arena.free at *
        dsimp only at *
        omega) id
    refine ⟨⟨step.at_, fun c mem => ?_, pool.over ?_, ?_⟩, ?_, ?_⟩
    · obtain ⟨i, chunk⟩ := h.chunks c mem
      exact ⟨i, chunk.same (same _ (List.mem_append_left _ (box_kept mem)))⟩
    · intro q mem x hit
      rw [parts_eq] at mem ⊢
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, .head _, hit⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨s.free, .tail _ (.head _), sub x hit⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (split x hit).elim (fun hit => ⟨s.free, .tail _ (.head _), hit⟩)
          fun hit => ⟨(s.data, s.off), .tail _ (.tail _ (.head _)), hit⟩
      · exact ⟨q, List.mem_append_left _ (.tail _ (.tail _ (.tail _ mem))), hit⟩
    · rw [parts_eq]
      refine List.pairwise_cons.mpr ⟨fun q mem x hit other => ?_, List.pairwise_cons.mpr
        ⟨fun q mem x hit other => ?_, List.pairwise_cons.mpr
          ⟨fun q mem x hit other => ?_, all⟩⟩⟩
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact a₁ s.free (.head _) x hit (sub x other)
        rcases List.mem_cons.mp mem with rfl | mem
        · exact (split x other).elim (a₁ s.free (.head _) x hit)
            (a₁ (s.data, s.off) (.tail _ (.head _)) x hit)
        · exact a₁ q (.tail _ (.tail _ mem)) x hit other
      · rcases List.mem_cons.mp mem with rfl | mem
        · unfold Hits Arena.free at *
          dsimp only at *
          bv_omega
        · exact f₁ q (.tail _ mem) x (sub x hit) other
      · exact (split x hit).elim (fun hit => f₁ q (.tail _ mem) x hit other)
          fun hit => u₁ q mem x hit other
    · intro q mem x hit
      rcases List.mem_cons.mp (show q ∈ (s.data, s.off) :: s.older from mem) with rfl | mem
      · refine ⟨(s.data, s.off + n), .head _, ?_⟩
        unfold Hits at *
        dsimp only at *
        omega
      · exact ⟨q, .tail _ mem, hit⟩
    · intro x hit
      have some : n ≠ 0 := fun zero => by
        rw [zero] at hit
        exact Nat.not_lt_zero _ hit
      refine ⟨(s.data, s.off + n), .head _, ?_⟩
      rw [place some] at hit
      unfold Hits at *
      dsimp only at *
      bv_omega
  · have shape : t.open ++ (t.kept ++ W) = (t.array, 8 * t.room) ::
        (c.data + BitVec.ofNat 64 n, c.size - n) :: (c.data, n) ::
          (c.box, 24) :: (chunkRanges s.chunks ++ W) := by
      rw [parts_eq, Arena.free, Arena.older, more, start, len, off]
      simp
    have old q (mem : q ∈ chunkRanges s.chunks ++ W) x (hit : Hits q x) :
        ∃ u ∈ s.free :: (s.kept ++ W), Hits u x := by
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨u, one, two⟩ := ranges_kept h.at_ mem hit
        rcases List.mem_cons.mp one with rfl | one
        · exact ⟨_, .head _, two⟩
        · exact ⟨u, .tail _ (List.mem_append_left _ one), two⟩
      · exact ⟨q, .tail _ (List.mem_append_right _ mem), hit⟩
    have live q (mem : q ∈ chunkRanges s.chunks ++ W) x (hit : Hits q x) : G.heap.live m x := by
      obtain ⟨u, one, two⟩ := old q mem x hit
      exact h.pool.live u (.tail _ one) x two
    refine ⟨⟨step.at_, fun d mem => ?_, pool.over ?_, ?_⟩, ?_, ?_⟩
    · rw [more] at mem
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨i, chunk⟩ := h.chunks d mem
        exact ⟨i, chunk.same (same _ (List.mem_append_left _ (box_kept mem)))⟩
      · obtain rfl := List.mem_singleton.mp mem
        exact ⟨i, new.at_⟩
    · intro q mem x hit
      rw [shape] at mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, List.mem_append_right _ (.head _), hit⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · refine ⟨t.free, List.mem_append_right _ (.tail _ (.head _)), ?_⟩
        rwa [Arena.free, start, len, off]
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, List.mem_append_right _ (.tail _ (.tail _ (.head _))), hit⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · refine ⟨_, List.mem_append_right _ (.tail _ (.tail _ (.tail _ ?_))), hit⟩
        rw [more, List.drop_left]
        exact .head _
      · obtain ⟨u, one, two⟩ := old q mem x hit
        exact ⟨u, List.mem_append_left _ (.tail _ one), two⟩
    · rw [shape]
      have box := new.box.apart live (by simp)
      have data := new.data.apart live (by simp)
      have inner : Away (t.array, 8 * t.room) (chunkRanges s.chunks ++ W) := by
        refine slots.apart live fun o mem q at_ x hit other => ?_
        rw [List.mem_singleton.mp mem] at hit
        obtain ⟨u, one, two⟩ := old q at_ x other
        exact (List.pairwise_cons.mp h.pairs).1 u one x hit two
      have size := step.at_.size_le
      have inside := step.at_.inside
      rw [len, off] at inside
      rw [len] at size
      unfold arenaLimit at size
      have upper : Part (c.data + BitVec.ofNat 64 n, c.size - n) (c.data, c.size) :=
        fun x hit => by
          unfold Hits at *
          dsimp only at *
          bv_omega
      have lower : Part (c.data, n) (c.data, c.size) := fun x hit => Nat.lt_of_lt_of_le hit inside
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr
        ⟨?_, List.pairwise_cons.mpr ⟨box, h.whole⟩⟩⟩⟩
      · exact List.forall_mem_cons.mpr ⟨four.mono_right upper, List.forall_mem_cons.mpr
          ⟨four.mono_right lower, List.forall_mem_cons.mpr ⟨three, inner⟩⟩⟩
      · exact List.forall_mem_cons.mpr ⟨(split_apart _ (by omega)).symm,
          List.forall_mem_cons.mpr ⟨(new.apart.mono_right upper).symm,
            fun q mem => (data q mem).mono upper⟩⟩
      · exact List.forall_mem_cons.mpr ⟨(new.apart.mono_right lower).symm,
          fun q mem => (data q mem).mono lower⟩
    · intro q mem x hit
      obtain ⟨u, one, two⟩ := kept_ranges h.at_ mem hit
      refine ⟨u, List.mem_append_right _ ?_, two⟩
      rwa [more, List.dropLast_concat]
    · intro x hit
      refine ⟨(t.data, t.off), .head _, ?_⟩
      rwa [start, off]

end BtcLean.Impl.ISA.RV64.Decode
