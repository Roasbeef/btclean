import BtcLean.Impl.ISA.RV64.Decode.ArenaRelease

/-!
  # The function that returns the script buffer of the block reader

  btcd runs this function when the block reader ends. X26 points to its variable, the script
  buffer.

  Checked claims:

  * `leads_releaseArena`: the function gives the script buffer away.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {pool : Nat → Word} {a : Word}

set_option maxRecDepth 65536 in
/-- The function gives the script buffer away. -/
theorem leads_releaseArena (rt : Runtime G) (pools : ScriptPools G pool)
    (gl : PoolGlobals G S pool) {s : Arena} (jumps : Linked G.p BtcdJumpsRV64.image m)
    (code : Linked G.p BtcdDecodeRV64.image m)
    (ready : Ready G S r m [(a, 72), (s.array, 8 * s.room)]
      ((r 26, 16) :: chunkRanges s.chunks) (G.deep + 80 + 56 + 16) (9 * G.fee))
    (vars : Shown G.p.readable 8 (r 26, 16)) (ptr : readLE m (r 26 + 8#64) 8 = a)
    (apart : ∀ t ∈ chunkRanges s.chunks, Apart t (r 26, 16))
    (able : ∀ t ∈ chunkRanges s.chunks, Able G S t) (pairs : (chunkRanges s.chunks).Pairwise Apart)
    (arena : ArenaAt G m a s)
    (chunks : ∀ c ∈ s.chunks, ∃ i, ChunkAt G m c i) (off : Off G (a, 72))
    (off' : Off G (s.array, 8 * s.room)) (far : ∀ t ∈ chunkRanges s.chunks, Off G t) :
    Leads G.p G.lib ⟨btcdRV64BlockDecodeReleaseBase, r, m⟩
      (Gave G ⟨btcdRV64BlockDecodeReleaseBase, r, m⟩ []
        ((a, 72) :: (s.array, 8 * s.room) :: chunkRanges s.chunks) (9 * G.fee)
          fun _ _ => True) := by
  have self := arena.self
  have slots := arena.slots
  refine Leads.mono ?_ fun _ (h : Gave G _ [(a, 72), (s.array, 8 * s.room)] _ _ _ _) =>
    h.narrow fun x _ two => outside_iff.mpr fun t mem => outside_iff.mp two t ?_
  · have owned := ready.pool (l := [(r 26, 16)]) (hs := chunkRanges s.chunks) (n := 16)
      (sp := r 2 + 18446744073709551600#64) able
      (fun t mem => List.forall_mem_singleton.mpr (apart t mem)) (by omega) (by
        rw [BitVec.sub_eq_add_neg]
        rfl)
    replace ready := ready.known (l := [(r 26, 16)]) (hs := chunkRanges s.chunks)
    go_start 16
    go_run
    replace now := now.widen (hs := chunkRanges s.chunks)
    have both : Now G S ⟨r 2, [(a, 72), (s.array, 8 * s.room)] ++ chunkRanges s.chunks,
        9 * G.fee, m⟩
        (r 2 + 18446744073709551600#64) (G.deep + 80 + 56)
        ([(r 2 + 18446744073709551600#64, 16)] ++ [(a, 72), (s.array, 8 * s.room)])
        ([(r 2 + 18446744073709551600#64, 16), (r 26, 16)] ++ [(a, 72), (s.array, 8 * s.room)])
        [] (9 * G.fee) m := by
      refine now.less ?_ ?_ ?_ le_rfl le_rfl <;>
        (try simp only [List.cons_append, List.nil_append]) <;> region
    have pool₁ := (both.pool (List.forall_mem_cons.mpr
      ⟨by region, List.forall_mem_singleton.mpr (by region)⟩)).join (owned.less
      (qs := [(r 2 + 18446744073709551600#64, 16), (r 26, 16)]) (by
        simp only [List.cons_append, List.nil_append]
        region))
    have back : readLE (storeLE 8 (storeLE 8 m (r 2 + 18446744073709551600#64) (r 1))
        (r 2 + 18446744073709551600#64) (r 1)) (r 2 + 18446744073709551600#64) 8 = r 1 := by
      rv_fact
    have kept := pool₁.same (w := [(r 2 + 18446744073709551600#64, 16)])
      (m' := storeLE 8 (storeLE 8 m (r 2 + 18446744073709551600#64) (r 1))
        (r 2 + 18446744073709551600#64) (r 1)) (by region) (by region)
    refine leads_give (gs := (a, 72) :: (s.array, 8 * s.room) :: chunkRanges s.chunks) (hs := [])
      (given' := []) both.drop_pool (by simpa using pool₁) (fun _ _ q mem => nomatch mem)
      (leads_release rt pools gl jumps code ((now.ready_pool (qs := []) (owned.less ?_) ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_)) able pairs ?_ ?_ ?_ ?_ off' far) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    rotate_right
    · intro q heap top thread' now still spares _ _ _ frozen
      simp only [↓readPut, addLiterals, BitVec.add_assoc] at spares
      rv_transport frozen
      simp only [readPut]
      go_run
      refine Leads.mono ?_ fun _ h => Returned.gave h []
      go_return
    all_goals try simp only [↓readPut, BitVec.add_assoc, addLiterals, List.cons_append,
      List.nil_append]
    case refine_14 =>
      intro c mem
      obtain ⟨i, chunk⟩ := chunks c mem
      exact ⟨i, chunk.same (kept _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨c, mem, .head _⟩)))⟩
    all_goals try first | exact le_rfl | exact off | (go_side; done)
    · exact arena.same (by region) (by region)
    · exact List.forall_mem_cons.mpr ⟨off, List.forall_mem_cons.mpr ⟨off', far⟩⟩
    · exact fun _ _ out => by rwa [List.append_nil]
    · exact fun _ _ out => out
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    tauto

end BtcLean.Impl.ISA.RV64.Decode
