import BtcLean.Impl.ISA.RV64.Decode.OwnMove

/-!
  # The script buffer at the start of btcd's transaction reader

  Checked claims:

  * `pairs_open`: the parts of a script buffer do not meet.
  * `ArenaOwn.start`: the function takes the script buffer from its caller.
  * `ArenaAt.reset`: the function uses the script buffer from its start again.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic
open Go

variable {G : Program} {S : Given} {A : Activation} {sp a : Word} {ks new : List (Word × Nat)}
  {m : Memory} {s : Arena} {depth k : Nat}

/-- The array and all chunks. -/
def arenaRanges (s : Arena) : List (Word × Nat) :=
  (s.array, 8 * s.room) :: chunkRanges s.chunks

/-- The free part and the part in use of a chunk do not meet. -/
theorem pairs_split {d : Word} {o n : Nat} {L : List (Word × Nat)} (le : o ≤ n)
    (small : n < 2 ^ 63) (h : ((d, n) :: L).Pairwise Apart) :
    ((d + BitVec.ofNat 64 o, n - o) :: (d, o) :: L).Pairwise Apart := by
  obtain ⟨one, two⟩ := List.pairwise_cons.mp h
  refine List.pairwise_cons.mpr ⟨fun q mem x hit other => ?_, List.pairwise_cons.mpr
    ⟨fun q mem x hit => one q mem x (Nat.lt_of_lt_of_le hit le), two⟩⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · unfold Hits at *
    dsimp only at *
    bv_omega
  · refine one q mem x ?_ other
    unfold Hits at *
    dsimp only at *
    bv_omega

/-- The parts of a script buffer do not meet. -/
theorem pairs_open (h : ArenaAt G m a s) (pairs : (arenaRanges s).Pairwise Apart) :
    (s.open ++ (s.kept ++ [])).Pairwise Apart := by
  have size := h.size_le
  have inside := h.inside
  unfold arenaLimit at size
  unfold arenaRanges at pairs
  rcases h.shape with ⟨none, zero⟩ | ⟨front, b, eq⟩
  · rw [zero, Nat.le_zero] at inside
    have no {p x : Word} (hit : Hits (p, 0) x) : False := Nat.not_lt_zero _ hit
    unfold Arena.open Arena.kept Arena.free
    rw [none, zero, inside]
    refine List.pairwise_cons.mpr ⟨fun q mem x _ other => ?_, List.pairwise_cons.mpr
      ⟨fun q _ x hit _ => no hit, List.pairwise_singleton _ _⟩⟩
    have empty : q.2 = 0 := by
      rcases List.mem_cons.mp mem with rfl | mem
      · rfl
      · have : q = (s.data, 0) := by simpa [chunkRanges] using mem
        rw [this]
    unfold Hits at other
    omega
  · rw [eq, ranges_append] at pairs
    unfold Arena.open Arena.kept Arena.free
    rw [eq]
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.toList_some,
      List.map_cons, List.map_nil, List.dropLast_concat, List.cons_append, List.nil_append,
      List.append_nil]
    have order : ((s.array, 8 * s.room) :: (chunkRanges front ++ chunkRanges
        [⟨b, s.data, s.size⟩])).Perm ((s.data, s.size) :: (s.array, 8 * s.room) :: (b, 24) ::
          chunkRanges front) := by
      have last : chunkRanges [⟨b, s.data, s.size⟩] = [(b, 24), (s.data, s.size)] := rfl
      rw [last]
      refine ((List.perm_append_comm.trans (.swap _ _ _)).cons _).trans (.swap _ _ _)
    have split := pairs_split inside (by omega)
      ((order.pairwise_iff fun h => h.symm).mp pairs)
    refine (List.Perm.pairwise_iff (fun h => h.symm) ?_).mp split
    exact ((List.Perm.swap _ _ _).cons _).trans (.swap _ _ _)

/-- The parts of a script buffer are parts of its ranges. -/
theorem open_ranges (h : ArenaAt G m a s) : Inside (s.open ++ (s.kept ++ [])) (arenaRanges s) := by
  intro q mem x hit
  have size := h.size_le
  have inside := h.inside
  unfold arenaLimit at size
  rw [List.append_nil] at mem
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, .head _, hit⟩
    · obtain rfl := List.mem_singleton.mp mem
      rcases h.shape with ⟨-, zero⟩ | ⟨front, b, eq⟩
      · unfold Arena.free Hits at hit
        dsimp only at hit
        omega
      · refine ⟨(s.data, s.size), .tail _ ?_, ?_⟩
        · rw [eq, ranges_append]
          exact List.mem_append_right _ (.tail _ (.head _))
        · unfold Arena.free Hits at hit
          unfold Hits
          dsimp only at *
          bv_omega
  · obtain ⟨u, one, two⟩ := kept_ranges h mem hit
    exact ⟨u, .tail _ one, two⟩

/-- The function takes the script buffer from its caller. -/
theorem ArenaOwn.start (now : Now G S A sp depth (ks ++ [(s.array, 8 * s.room)])
      (ks ++ [(s.array, 8 * s.room)]) new k m)
    (pool : Pool G S A sp (ks ++ [(s.array, 8 * s.room)]) (chunkRanges s.chunks) m)
    (arena : ArenaAt G m a s) (chunks : ∀ c ∈ s.chunks, ∃ i, ChunkAt G m c i)
    (pairs : (chunkRanges s.chunks).Pairwise Apart) (away : Away (s.array, 8 * s.room) ks) :
    Now G S A sp depth ks ks new k m ∧ ArenaOwn G S A sp ks [] m a s := by
  have left : Covered ks (ks ++ [(s.array, 8 * s.room)]) := fun q mem =>
    ⟨q, List.mem_append_left _ mem, fun _ => id⟩
  have right : Covered [(s.array, 8 * s.room)] (ks ++ [(s.array, 8 * s.room)]) := fun q mem =>
    ⟨q, List.mem_append_right _ mem, fun _ => id⟩
  have pairs' : (arenaRanges s).Pairwise Apart := List.pairwise_cons.mpr
    ⟨fun q mem => (pool.away q mem _ (List.mem_append_right _ (.head _))).symm, pairs⟩
  exact ⟨now.less left left (fun q mem => ⟨q, mem, fun _ => id⟩) le_rfl le_rfl, arena, chunks,
    ((now.aside right right (List.forall_mem_singleton.mpr away)).join (pool.less left)).over
      (open_ranges arena), pairs_open arena pairs'⟩

/-- The function uses the script buffer from its start again. -/
theorem ArenaAt.reset (h : ArenaAt G m a s) (apart : Apart (a, 72) (s.array, 8 * s.room)) :
    ArenaAt G (storeLE 8 (storeLE 8 m (a + 56#64) 0#64) (a + 48#64) 0#64) a
      { s with off := 0, used := 0 } := by
  have first := h.ptr
  have second := h.count
  have third := h.cap
  have four := h.data
  have five := h.len
  have six := h.space
  have seven := h.alive
  refine ⟨h.self, h.slots, h.few, h.fit, ?_, ?_, ?_, ?_, h.bytes, ?_, ?_, ?_, ?_, ?_, ?_, h.last,
    h.climbs, Nat.zero_le _, le_rfl, Nat.zero_le _⟩
  case refine_4 =>
    intro i lt
    have := h.fit
    exact (Same.read (r := (s.array, 8 * s.room)) (by region) (by region)).trans (h.items i lt)
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Decode
