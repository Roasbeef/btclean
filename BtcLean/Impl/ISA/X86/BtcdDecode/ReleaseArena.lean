import BtcLean.Impl.ISA.X86.BtcdDecode.ArenaRelease

/-!
  # The function that returns the script buffer of btcd's block reader on x86-64

  btcd runs this function when the block reader ends. RDX points to its variable,
  the script buffer.

  Checked claims:

  * `leads_releaseArena`: the function gives the script buffer away.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Able Given Off Now Pool)
open BtcLean.Impl.ISA.RV64.Decode (Arena ArenaAt ChunkAt chunkRanges)
open BtcLean.Impl.ISA.X86.Go Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}
  {pool : Nat → Word} {a : Word}

set_option maxRecDepth 65536 in
/-- The function gives the script buffer away. -/
theorem leads_releaseArena (rt : Runtime G) (pools : ScriptPools G pool)
    (gl : PoolGlobals G S pool) {s : Arena} (code : Linked G.p BtcdDecodeAMD64.image m)
    (ready : Ready G S r m [(a, 72), (s.array, 8 * s.room)]
      ((r 2, 16) :: chunkRanges s.chunks) (G.deep + 88 + 64 + 24) (9 * G.fee))
    (vars : Shown (reads G.p) 8 (r 2, 16)) (ptr : readLE m (r 2 + 8#64) 8 = a)
    (apart : ∀ t ∈ chunkRanges s.chunks, Apart t (r 2, 16))
    (able : ∀ t ∈ chunkRanges s.chunks, Able G.base S t)
    (pairs : (chunkRanges s.chunks).Pairwise Apart) (arena : ArenaAt G.base m a s)
    (chunks : ∀ c ∈ s.chunks, ∃ i, ChunkAt G.base m c i) (off : Off G.base (a, 72))
    (off' : Off G.base (s.array, 8 * s.room))
    (far : ∀ t ∈ chunkRanges s.chunks, Off G.base t) :
    Leads G.p G.lib ⟨btcdAMD64BlockDecodeReleaseBase, r, f, m, fs⟩
      (Gave G ⟨btcdAMD64BlockDecodeReleaseBase, r, f, m, fs⟩ []
        ((a, 72) :: (s.array, 8 * s.room) :: chunkRanges s.chunks) (9 * G.fee)
          fun _ _ => True) := by
  have self : Owned (reads G.p) (writes G.p) 8 (a, 72) := arena.self
  have slots : Owned (reads G.p) (writes G.p) 8 (s.array, 8 * s.room) := arena.slots
  refine Leads.mono ?_ fun _ (h : Gave G _ [(a, 72), (s.array, 8 * s.room)] _ _ _ _) =>
    h.narrow fun x _ two => outside_iff.mpr fun t mem => outside_iff.mp two t ?_
  · have owned := ready.pool (l := [(r 2, 16)]) (hs := chunkRanges s.chunks) (n := 24)
      (sp := r 4 + 18446744073709551592#64) able
      (fun t mem => by
        refine away_cons (fun x one two => ?_) fun u one => ?_
        · exact off_return ready (far t mem) (r 4, 8) (.head _) x one two
        · obtain rfl := List.mem_singleton.mp one
          exact apart t mem) (by omega) (by
        rw [BitVec.sub_eq_add_neg]
        rfl)
    replace ready := ready.known (l := [(r 2, 16)]) (hs := chunkRanges s.chunks)
    xgo_start 16
    xgo_run
    have wide := now.widen (hs := chunkRanges s.chunks)
    have both : Now G.base S
        ⟨r 4, [(a, 72), (s.array, 8 * s.room)] ++ chunkRanges s.chunks, 9 * G.fee, m⟩
        (r 4 + 18446744073709551592#64) (G.deep + 88 + 64)
        ([(r 4 + 18446744073709551592#64, 24)] ++ [(a, 72), (s.array, 8 * s.room)])
        ([(r 4 + 18446744073709551592#64, 24), (r 4, 8), (r 2, 16)] ++
          [(a, 72), (s.array, 8 * s.room)]) [] (9 * G.fee) m := by
      simp only [List.cons_append, List.nil_append]
      exact wide.less (by region) (by region) (by region) le_rfl le_rfl
    have pool₁ := (both.pool (List.forall_mem_cons.mpr
      ⟨by region, List.forall_mem_singleton.mpr (by region)⟩)).join (owned.less
      (qs := [(r 4 + 18446744073709551592#64, 24), (r 4, 8), (r 2, 16)]) (by
        simp only [List.cons_append, List.nil_append]
        region))
    have kept := owned.same (w := [(r 4 + 18446744073709551592#64, 24)])
      (m' := storeLE 8 (storeLE 8 m (r 4 + 18446744073709551608#64) (r 5))
        (r 4 + 18446744073709551592#64) 7723607#64)
      (by simp only [List.cons_append, List.nil_append]; region) (by region)
    refine leads_give (gs := (a, 72) :: (s.array, 8 * s.room) :: chunkRanges s.chunks) (hs := [])
      (given' := []) (rs := [(r 4 + 18446744073709551600#64, 8)]) (c := 9 * G.fee)
      (out' := fun _ _ => True) both.drop_pool (by simpa using pool₁) (fun _ _ q mem => nomatch mem)
      ?call ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    case call =>
      have run := leads_release rt pools gl (s := s)
        (f := minus (r 4 + 18446744073709551608#64) 8#64) (fs := fs)
        (r := put (put (put r 5 (r 4 + 18446744073709551608#64)) 4
          (r 4 + 18446744073709551592#64)) 0 a) code (ready_pool (qs := []) wide owned ?_ ?_ ?_
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) able pairs ?_ ?_ ?_ ?_ off' far
      · simp only [↓readPut, BitVec.add_assoc, addLiterals] at run
        exact run
      all_goals try simp only [↓readPut]
      case refine_18 =>
        intro c mem
        obtain ⟨i, chunk⟩ := chunks c mem
        exact ⟨i, chunk.same (kept _ (List.mem_flatMap.mpr ⟨c, mem, .head _⟩))⟩
      case refine_19 => exact off
      case refine_17 => exact arena.same (by region) (by region)
      all_goals xgo_side
    case refine_7 =>
      exact List.forall_mem_cons.mpr ⟨off, List.forall_mem_cons.mpr ⟨off', far⟩⟩
    case refine_8 => exact fun _ _ out => by rwa [List.append_nil]
    case refine_9 => exact fun _ _ out => out
    case refine_13 =>
      intro q g heap top same forward now still spares _ _ _ frozen
      simp only [addLiterals, BitVec.add_assoc] at spares top
      x_transport frozen
      simp only [readMemory]
      xgo_run
      refine Leads.mono ?_ fun _ h => Returned.gave h []
      xgo_return
    all_goals try simp only [↓readPut]
    case refine_1 => region
    case refine_3 => region
    case refine_4 => region
    case refine_5 => region
    case refine_6 => exact le_rfl
    case refine_11 => exact .tail _ (.head _)
    case refine_12 => region
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    tauto

end BtcLean.Impl.ISA.X86.BtcdDecode
