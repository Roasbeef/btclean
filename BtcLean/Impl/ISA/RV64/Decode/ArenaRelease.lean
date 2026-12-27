import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.RV64.Decode.ChunkList
import BtcLean.Impl.ISA.RV64.Decode.PutChunk

/-!
  # The function release of btcd on RV64

  The function gives all chunks of a script buffer back to their pools. Then it
  gives the script buffer away.

  Checked claims:

  * `leads_release`: the caller does not have the script buffer any more.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {pool : Nat → Word}
  {a d : Word} {cap : Nat}

set_option maxRecDepth 65536 in
/-- The function is about to call `Pool.Put` for the script buffer. -/
private theorem leads_releasePut (pools : ScriptPools G pool) {u : Nat → Word} {heap : Memory}
    {ws rs : List (Word × Nat)} {cost cost' k : Nat} {m₀ : Memory}
    (code : Linked G.p BtcdDecodeRV64.image heap)
    (ready : Ready G S r m₀ rs [] (G.deep + 80 + 56) cost')
    (now : Now G S ⟨r 2, ws, cost, m⟩ (r 2 + 18446744073709551560#64) (G.deep + 80)
      [(r 2 + 18446744073709551560#64, 56), (r 2 + 8#64, 8), (a, 72), (d, 8 * cap)]
      [(r 2 + 18446744073709551560#64, 56), (r 2 + 8#64, 8), (a, 72), (d, 8 * cap)] [] k heap)
    (paid : G.fee ≤ k) (blank : BlankArena G heap a d cap)
    (off : Off G (a, 72)) (off' : Off G (d, 8 * cap))
    (one : Apart (r 2 + 18446744073709551560#64, 56) (a, 72))
    (two : Apart (r 2 + 18446744073709551560#64, 56) (d, 8 * cap))
    (three : Apart (r 2 + 8#64, 8) (a, 72)) (four : Apart (r 2 + 8#64, 8) (d, 8 * cap))
    (five : Apart (a, 72) (d, 8 * cap))
    (u1 : u 1 = 2739784#64)
    (u2 : u 2 = r 2 + 18446744073709551560#64) (u27 : u 27 = G.thread)
    (u10 : u 10 = arenaPool) (u11 : u 11 = arenaType) (u12 : u 12 = a)
    (back : readLE heap (r 2 + 18446744073709551560#64) 8 = r 1) :
    Leads G.p G.lib ⟨0x8a768#64, u, heap⟩
      (Gave G ⟨btcdRV64ArenaReleaseBase, r, m⟩ ws [(a, 72), (d, 8 * cap)] cost
        fun _ _ => True) := by
  have both : Now G S _ _ _ ([(r 2 + 18446744073709551560#64, 56), (r 2 + 8#64, 8)] ++
      [(a, 72), (d, 8 * cap)]) ([(r 2 + 18446744073709551560#64, 56), (r 2 + 8#64, 8)] ++
      [(a, 72), (d, 8 * cap)]) [] _ heap := now
  have owned : Pool G S _ _ _ ([(a, 72), (d, 8 * cap)] ++ []) _ :=
    both.pool (List.forall_mem_cons.mpr ⟨by region, List.forall_mem_cons.mpr
      ⟨by region, fun _ mem => nomatch mem⟩⟩)
  clear now
  have now := both.drop_pool
  clear both
  have still := now.world.still
  have skirts := now.skirts
  go_rest 56
  go_give owned [] pools.putArena S _ _ a d cap with q heap done
  · exact fun _ _ _ mem => nomatch mem
  · exact List.forall_mem_cons.mpr ⟨off, List.forall_mem_singleton.mpr off'⟩
  · exact fun _ _ out => by rwa [List.append_nil]
  · exact fun _ out _ => out
  go_run
  refine Leads.mono ?_ fun _ h => Returned.gave h []
  go_return

set_option maxRecDepth 65536 in
/-- The function has given `j` chunks away. The chunks `cs` are left. -/
private theorem leads_releaseLoop (rt : Runtime G) (pools : ScriptPools G pool)
    (gl : PoolGlobals G S pool) {rs : List (Word × Nat)} {cost' : Nat} {m₀ : Memory}
    (ready : Ready G S r m₀ rs [] (G.deep + 80 + 56) cost')
    (self : Owned G.p.readable G.p.writable 8 (a, 72))
    (array : Owned G.p.readable G.p.writable 8 (d, 8 * cap)) (few : cap ≤ 1024)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8))
    (off : Off G (a, 72)) (off' : Off G (d, 8 * cap))
    (one : Apart (r 2 + 18446744073709551560#64, 56) (a, 72))
    (two : Apart (r 2 + 18446744073709551560#64, 56) (d, 8 * cap))
    (three : Apart (r 2 + 8#64, 8) (a, 72)) (four : Apart (r 2 + 8#64, 8) (d, 8 * cap))
    (five : Apart (a, 72) (d, 8 * cap)) {len : Nat} (cs : List Chunk) :
    ∀ (j : Nat) (u : Nat → Word) (m heap : Memory) (ws : List (Word × Nat)) (cost k : Nat),
      Linked G.p BtcdJumpsRV64.image heap → Linked G.p BtcdDecodeRV64.image heap →
      Now G S ⟨r 2, ws, cost, m⟩ (r 2 + 18446744073709551560#64) (G.deep + 80)
        [(r 2 + 18446744073709551560#64, 56), (r 2 + 8#64, 8), (a, 72), (d, 8 * cap)]
        [(r 2 + 18446744073709551560#64, 56), (r 2 + 8#64, 8), (a, 72), (d, 8 * cap)] [] k heap →
      Pool G S ⟨r 2, ws, cost, m⟩ (r 2 + 18446744073709551560#64)
        [(r 2 + 18446744073709551560#64, 56), (r 2 + 8#64, 8), (a, 72), (d, 8 * cap)]
        (chunkRanges cs) heap →
      (chunkRanges cs).Pairwise Apart → (∀ s ∈ chunkRanges cs, Off G s) →
      (∀ c ∈ cs, ∃ i, ChunkAt G heap c i) → BoxesAt heap (d + BitVec.ofNat 64 (8 * j)) cs →
      j + cs.length = len → len ≤ cap → 2 * G.fee * cs.length + G.fee ≤ k →
      readLE heap a 8 = d → readLE heap (a + 8#64) 8 = BitVec.ofNat 64 len →
      readLE heap (a + 16#64) 8 = BitVec.ofNat 64 cap →
      readLE heap (r 2 + 18446744073709551560#64) 8 = r 1 →
      readLE heap (r 2 + 18446744073709551600#64) 8 = BitVec.ofNat 64 len →
      readLE heap (r 2 + 8#64) 8 = a → u 2 = r 2 + 18446744073709551560#64 → u 27 = G.thread →
      u 5 = d + BitVec.ofNat 64 (8 * j) → u 6 = BitVec.ofNat 64 len → u 7 = BitVec.ofNat 64 j →
      u 10 = a →
      Leads G.p G.lib ⟨btcdRV64ArenaReleaseBase + 84#64, u, heap⟩
        (Gave G ⟨btcdRV64ArenaReleaseBase, r, m⟩ ws ((a, 72) :: (d, 8 * cap) :: chunkRanges cs)
          cost fun _ _ => True) := by
  have barrier := rt.flag
  induction cs with
  | nil =>
    intro j u m heap ws cost k jumps code now owned _ _ _ _ all fit paid ptr count room back size
      arg u2 u27 u5 u6 u7 u10
    rw [List.length_nil, Nat.add_zero] at all
    subst all
    go_rest 56
    go_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr le_rfl)]
    go_run
    go_meet 0x29ce1a [10 ↦ a] with q heap₁
    go_run
    refine leads_releasePut pools code ready (now.stores ?_) (by omega) ?_ off off' one two three
      four five ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · region
    · exact ⟨self, array, few, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact⟩
    all_goals rv_fact
  | cons c cs ih =>
    intro j u m heap ws cost k jumps code now owned pairs far chunks boxes all fit paid ptr count
      room back size arg u2 u27 u5 u6 u7 u10
    rw [List.length_cons] at all paid
    obtain ⟨box, boxes⟩ := boxes
    obtain ⟨i, chunk⟩ := chunks c (.head _)
    rw [ranges_cons] at owned pairs far ⊢
    rw [Nat.mul_add, Nat.mul_one] at paid
    have away := owned.away (c.box, 24) (.head _)
    have away' := owned.away (c.data, c.size) (.tail _ (.head _))
    obtain ⟨inner, _, cross⟩ := List.pairwise_append.mp pairs
    have apart : Apart (c.box, 24) (c.data, c.size) :=
      (List.pairwise_cons.mp inner).1 _ (.head _)
    go_rest 56
    go_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    go_run
    go_give owned ((a, 72) :: (d, 8 * cap) :: chunkRanges cs) leads_putChunk pools gl code _ _
      (chunk.same (by region)) with q heap₁ done
    · exact fun s mem => far s (List.mem_append_left _ mem)
    · exact cross
    · exact fun s mem => far s (List.mem_append_left _ mem)
    · intro x _ out
      simp only [outside_iff, List.mem_cons, List.mem_append] at out ⊢
      exact fun s mem => out s (by tauto)
    · exact fun _ out _ => out
    have kept := bytes
    have shift : BitVec.ofNat 64 j <<< 3 = BitVec.ofNat 64 (8 * j) := by
      rw [Nat.mul_comm]
      apply BitVec.eq_of_toNat_eq
      simp [Nat.shiftLeft_eq]
    go_run
    rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
    go_run
    rw [shift]
    go_meet_keep owned 0x29cda2 [5 ↦ d + BitVec.ofNat 64 (8 * j), 6 ↦ BitVec.ofNat 64 j, 12 ↦ a]
      with q₂ heap₂
    go_run 84
    have behind : Apart (d + BitVec.ofNat 64 (8 * j), 8)
        (d + BitVec.ofNat 64 (8 * j) + 8#64, 8 * cs.length) := split_apart _ (by omega)
    have part : Part (d + BitVec.ofNat 64 (8 * j) + 8#64, 8 * cs.length) (d, 8 * cap) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      region
    have tail : BoxesAt (storeLE 8 heap₂ (d + BitVec.ofNat 64 (8 * j)) 0#64)
        (d + BitVec.ofNat 64 (8 * j) + 8#64) cs := boxes.same (by region)
    have next := owned.stores now.able (m' := storeLE 8 heap₂ (d + BitVec.ofNat 64 (8 * j)) 0#64)
      (by region)
    have same := owned.same (fun q mem => ⟨q, mem, .refl⟩)
      (m' := storeLE 8 heap₂ (d + BitVec.ofNat 64 (8 * j)) 0#64) (by region)
    refine ih (j + 1) _ _ _ _ _ _ jumps code (now.stores (by region)) next
      (List.pairwise_append.mp pairs).2.1 (fun s mem => far s (List.mem_append_right _ mem))
      (fun x mem => ?_) ?_ (by omega) fit (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · obtain ⟨i, chunk⟩ := chunks x (.tail _ mem)
      have at_ : (x.box, 24) ∈ chunkRanges cs := List.mem_flatMap.mpr ⟨x, mem, .head _⟩
      exact ⟨i, chunk.same fun y hit =>
        (same _ at_ y hit).trans ((bytes _ at_ y hit).trans (kept _ at_ y hit))⟩
    · rwa [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]
    all_goals try rw [BitVec.ofNat_add j 1]
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The function gives the script buffer at X10 away. -/
theorem leads_release (rt : Runtime G) (pools : ScriptPools G pool) (gl : PoolGlobals G S pool)
    {s : Arena} (jumps : Linked G.p BtcdJumpsRV64.image m)
    (code : Linked G.p BtcdDecodeRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 8), (r 10, 72), (s.array, 8 * s.room)]
      (chunkRanges s.chunks) (G.deep + 80 + 56) (9 * G.fee))
    (able : ∀ t ∈ chunkRanges s.chunks, Able G S t) (pairs : (chunkRanges s.chunks).Pairwise Apart)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8)) (arena : ArenaAt G m (r 10) s)
    (chunks : ∀ c ∈ s.chunks, ∃ i, ChunkAt G m c i) (off : Off G (r 10, 72))
    (off' : Off G (s.array, 8 * s.room)) (far : ∀ t ∈ chunkRanges s.chunks, Off G t) :
    Leads G.p G.lib ⟨btcdRV64ArenaReleaseBase, r, m⟩
      (Gave G ⟨btcdRV64ArenaReleaseBase, r, m⟩ [(r 2 + 8#64, 8)]
        ((r 10, 72) :: (s.array, 8 * s.room) :: chunkRanges s.chunks) (9 * G.fee)
          fun _ _ => True) := by
  have self := arena.self
  have alive := arena.alive
  have ptr := arena.ptr
  have count := arena.count
  have cap := arena.cap
  have few := climbs_few arena.climbs
  have owned : Pool G S _ _ [(r 2 + 18446744073709551560#64, 56), (r 2 + 8#64, 8), (r 10, 72),
      (s.array, 8 * s.room)] _ _ := (ready.pool (l := []) (hs := chunkRanges s.chunks) (n := 56)
    (sp := r 2 + 18446744073709551560#64) able
    (fun _ _ _ mem => (nomatch mem)) (by omega) (by
      rw [BitVec.sub_eq_add_neg]
      rfl))
  replace ready := ready.known (l := []) (hs := chunkRanges s.chunks)
  refine Leads.mono ?_ fun _ (h : Gave G _ ([(r 2 + 8#64, 8), (r 10, 72), (s.array, 8 * s.room)] ++
    chunkRanges s.chunks) _ _ _ _) => h.narrow fun x one two => outside_iff.mpr fun t mem => ?_
  · go_start 56
    go_run 84
    refine leads_releaseLoop rt pools gl ready self arena.slots arena.few spill off off' ?_ ?_ ?_ ?_
      ?_ (len := s.chunks.length) s.chunks 0 _ _ _ _ _ _ jumps code
      (now.widen.stores ?_) (owned.stores now.able ?_) pairs far (fun c mem => ?_) ?_
      (Nat.zero_add _) arena.fit ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    iterate 7 region
    · obtain ⟨i, chunk⟩ := chunks c mem
      have at_ : (c.box, 24) ∈ chunkRanges s.chunks := List.mem_flatMap.mpr ⟨c, mem, .head _⟩
      exact ⟨i, chunk.same (owned.same (fun q mem => ⟨q, mem, .refl⟩) (by region) _ at_)⟩
    · rw [Nat.mul_zero, BitVec.add_zero]
      exact boxes_at (arena.same (by region) (by region)).items
    · have := Nat.mul_le_mul_left (2 * G.fee) few
      omega
    all_goals rv_fact
  · rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact outside_iff.mp one _ (.head _)
      · exact outside_iff.mp two t (List.mem_append_left (chunkRanges s.chunks) mem)
    · exact outside_iff.mp two t (.tail _ (.tail _ mem))

end BtcLean.Impl.ISA.RV64.Decode
