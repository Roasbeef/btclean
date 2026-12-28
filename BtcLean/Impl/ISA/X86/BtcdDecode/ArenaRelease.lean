import BtcLean.Impl.ISA.RV64.Decode.ChunkList
import BtcLean.Impl.ISA.X86.BtcdDecode.PutChunk
import BtcLean.Impl.ISA.X86.Chain.Go.Leaf
import BtcLean.Impl.ISA.X86.Chain.Go.PoolMeet

/-!
  # The function release of btcd on x86-64

  The function gives all chunks of a script buffer back to their pools. Then it
  gives the script buffer away.

  Checked claims:

  * `leads_release`: the caller does not have the script buffer any more.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Able Given Off Now Pool)
open BtcLean.Impl.ISA.RV64.Go (count_le)
open BtcLean.Impl.ISA.RV64.Decode (Arena ArenaAt BlankArena BoxesAt Chunk ChunkAt boxes_at
  chunkRanges climbs_few ranges_cons split_apart)
open BtcLean.Impl.ISA.X86.Go Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}
  {pool : Nat → Word} {a d : Word} {cap : Nat}

/-- Writes to other places keep the structure without chunks. -/
private theorem blank_same {G : RV64.Go.Program} {m heap : Memory} {a d : Word} {cap : Nat}
    (h : BlankArena G m a d cap) (same : Same (a, 72) m heap) : BlankArena G heap a d cap :=
  { h with
    ptr := (same.read (by region)).trans h.ptr
    count := (same.read (by region)).trans h.count
    room := (same.read (by region)).trans h.room
    len := (same.read (by region)).trans h.len
    space := (same.read (by region)).trans h.space
    off := (same.read (by region)).trans h.off }

/-- A range off the stack does not meet the return address. -/
theorem off_return {rs l : List (Word × Nat)} {depth cost : Nat} {s : Word × Nat}
    (ready : Ready G S r m rs l depth cost) (off : Off G.base s) : Away s [(r 4, 8)] := by
  intro t mem x hit other
  obtain rfl := List.mem_singleton.mp mem
  have low : G.heap.floor + depth ≤ (r 4).toNat := ready.stack.low
  have high := ready.high
  have top := G.top_le
  have inner : (x - r 4).toNat < 8 := other
  have bounds : G.heap.floor ≤ x.toNat ∧ x.toNat < G.top := by
    have := (r 4).isLt
    rw [BitVec.toNat_sub] at inner
    omega
  rcases off x hit with below | above
  · exact absurd (bounds.1) (Nat.not_le.mpr below)
  · exact absurd (bounds.2) (Nat.not_lt.mpr above)

set_option maxRecDepth 65536 in
/-- The function is about to call `Pool.Put` for the script buffer. -/
private theorem leads_releasePut (pools : ScriptPools G pool) {u : Nat → Word} {heap : Memory}
    {g : Flags} {ws rs : List (Word × Nat)} {cost cost' k : Nat} {m₀ : Memory}
    (code : Linked G.p BtcdDecodeAMD64.image heap)
    (ready : Ready G S r m₀ rs [] (G.deep + 88 + 64) cost')
    (now : Now G.base S ⟨r 4, ws, cost, m⟩ (r 4 + 18446744073709551552#64) (G.deep + 88)
      [(r 4 + 18446744073709551552#64, 64), (r 4 + 8#64, 8), (a, 72), (d, 8 * cap)]
      [(r 4 + 18446744073709551552#64, 64), (r 4 + 8#64, 8), (a, 72), (d, 8 * cap), (r 4, 8)]
      [] k heap)
    (mid : Midway G 56 r m u heap) (paid : G.fee ≤ k) (blank : BlankArena G.base heap a d cap)
    (off : Off G.base (a, 72)) (off' : Off G.base (d, 8 * cap))
    (one : Apart (r 4 + 18446744073709551552#64, 64) (a, 72))
    (two : Apart (r 4 + 18446744073709551552#64, 64) (d, 8 * cap))
    (three : Apart (r 4 + 8#64, 8) (a, 72)) (four : Apart (r 4 + 8#64, 8) (d, 8 * cap))
    (five : Apart (a, 72) (d, 8 * cap))
    (u0 : u 0 = arenaPool) (u3 : u 3 = arenaType) (u1 : u 1 = a)
    (ret : readLE m (r 4) 8 = readLE m₀ (r 4) 8) :
    Leads G.p G.lib ⟨btcdAMD64ArenaReleaseBase + 227#64, u, g, heap, fs⟩
      (Gave G ⟨btcdAMD64ArenaReleaseBase, r, f, m, fs⟩ ws [(a, 72), (d, 8 * cap)] cost
        fun _ _ => True) := by
  xgo_resume 56
  have both : Now G.base S ⟨r 4, ws, cost, m⟩ (r 4 + 18446744073709551552#64) (G.deep + 88)
      ([(r 4 + 18446744073709551552#64, 64), (r 4 + 8#64, 8)] ++ [(a, 72), (d, 8 * cap)])
      ([(r 4 + 18446744073709551552#64, 64), (r 4 + 8#64, 8), (r 4, 8)] ++
        [(a, 72), (d, 8 * cap)]) [] k heap := by
    simp only [List.cons_append, List.nil_append]
    exact now.less (by region) (by region) (by region) le_rfl le_rfl
  have away₁ := off_return ready off
  have away₂ := off_return ready off'
  have owned : Pool G.base S ⟨r 4, ws, cost, m⟩ (r 4 + 18446744073709551552#64)
      [(r 4 + 18446744073709551552#64, 64), (r 4 + 8#64, 8), (r 4, 8)]
      ([(a, 72), (d, 8 * cap)] ++ []) heap :=
    both.pool (List.forall_mem_cons.mpr ⟨by region, List.forall_mem_cons.mpr
      ⟨by region, fun _ mem => nomatch mem⟩⟩)
  clear now
  have now := both.drop_pool
  clear both
  xgo_run
  xgo_give owned [] pools.putArena S _ _ _ fs a d cap with q heap' done
  · exact blank_same blank (by region)
  · exact fun _ _ _ mem => nomatch mem
  · exact List.forall_mem_cons.mpr ⟨off, List.forall_mem_singleton.mpr off'⟩
  · exact fun _ _ out => by rwa [List.append_nil]
  · exact fun _ out _ => out
  xgo_run
  refine Leads.mono ?_ fun _ h => Returned.gave h []
  xgo_return

set_option maxRecDepth 65536 in
/-- The function has given `j` chunks away. The chunks `cs` are left. -/
private theorem leads_releaseLoop (rt : Runtime G) (pools : ScriptPools G pool)
    (gl : PoolGlobals G S pool) {rs : List (Word × Nat)} {cost' : Nat} {m₀ : Memory}
    (ready : Ready G S r m₀ rs [] (G.deep + 88 + 64) cost')
    (self : Owned (reads G.p) (writes G.p) 8 (a, 72))
    (array : Owned (reads G.p) (writes G.p) 8 (d, 8 * cap)) (few : cap ≤ 1024)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8))
    (off : Off G.base (a, 72)) (off' : Off G.base (d, 8 * cap))
    (one : Apart (r 4 + 18446744073709551552#64, 64) (a, 72))
    (two : Apart (r 4 + 18446744073709551552#64, 64) (d, 8 * cap))
    (three : Apart (r 4 + 8#64, 8) (a, 72)) (four : Apart (r 4 + 8#64, 8) (d, 8 * cap))
    (five : Apart (a, 72) (d, 8 * cap)) {len : Nat} (cs : List Chunk) :
    ∀ (j : Nat) (u : Nat → Word) (g : Flags) (m heap : Memory) (ws : List (Word × Nat))
      (cost k : Nat),
      Linked G.p BtcdDecodeAMD64.image heap →
      Now G.base S ⟨r 4, ws, cost, m⟩ (r 4 + 18446744073709551552#64) (G.deep + 88)
        [(r 4 + 18446744073709551552#64, 64), (r 4 + 8#64, 8), (a, 72), (d, 8 * cap)]
        [(r 4 + 18446744073709551552#64, 64), (r 4 + 8#64, 8), (a, 72), (d, 8 * cap),
          (r 4, 8)] [] k heap →
      Pool G.base S ⟨r 4, ws, cost, m⟩ (r 4 + 18446744073709551552#64)
        [(r 4 + 18446744073709551552#64, 64), (r 4 + 8#64, 8), (a, 72), (d, 8 * cap),
          (r 4, 8)] (chunkRanges cs) heap →
      (chunkRanges cs).Pairwise Apart → (∀ s ∈ chunkRanges cs, Off G.base s) →
      (∀ c ∈ cs, ∃ i, ChunkAt G.base heap c i) →
      BoxesAt heap (d + BitVec.ofNat 64 (8 * j)) cs →
      j + cs.length = len → len ≤ cap → 2 * G.fee * cs.length + G.fee ≤ k →
      readLE heap a 8 = d → readLE heap (a + 8#64) 8 = BitVec.ofNat 64 len →
      readLE heap (a + 16#64) 8 = BitVec.ofNat 64 cap →
      readLE heap (r 4 + 18446744073709551592#64) 8 = BitVec.ofNat 64 len →
      readLE heap (r 4 + 18446744073709551600#64) 8 = d →
      readLE heap (r 4 + 8#64) 8 = a → Midway G 56 r m u heap →
      readLE m (r 4) 8 = readLE m₀ (r 4) 8 →
      u 0 = a → u 1 = BitVec.ofNat 64 j → u 2 = BitVec.ofNat 64 len → u 6 = d →
      Leads G.p G.lib ⟨btcdAMD64ArenaReleaseBase + 84#64, u, g, heap, fs⟩
        (Gave G ⟨btcdAMD64ArenaReleaseBase, r, f, m, fs⟩ ws
          ((a, 72) :: (d, 8 * cap) :: chunkRanges cs) cost fun _ _ => True) := by
  have barrier := rt.flag
  have away₁ := off_return ready off
  have away₂ := off_return ready off'
  induction cs with
  | nil =>
    intro j u g m heap ws cost k code now owned _ _ _ _ all fit paid ptr count room size data
      arg mid ret u0 u1 u2 u6
    rw [List.length_nil, Nat.add_zero] at all
    subst all
    xgo_resume 56
    xgo_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr le_rfl)]
    xgo_run
    xgo_meet 0x755076 [0 ↦ a] with q heap₁
    xgo_run 227
    refine leads_releasePut pools code ready (now.stores ?_) ?_ (by omega) ?_ off off' one two
      three four five ?_ ?_ ?_ ret
    · region
    · xgo_midway
    · exact ⟨self, array, few, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
        by x_fact⟩
    all_goals x_fact
  | cons c cs ih =>
    intro j u g m heap ws cost k code now owned pairs far chunks boxes all fit paid ptr count
      room size data arg mid ret u0 u1 u2 u6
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
    xgo_resume 56
    xgo_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    xgo_run
    xgo_give owned ((a, 72) :: (d, 8 * cap) :: chunkRanges cs) leads_putChunk pools gl
      with q heap₁ done
    · exact chunk.same (by region)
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
    xgo_run
    rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
    xgo_run
    xgo_meet_keep owned 0x754ff8 [1 ↦ a, 2 ↦ d, 3 ↦ BitVec.ofNat 64 j] with q₂ heap₂
    xgo_run 84
    rw [shift] at code ⊢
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
    refine ih (j + 1) _ _ heap₁ _ _ _ _ code (now.stores (by region)) next
      (List.pairwise_append.mp pairs).2.1 (fun s mem => far s (List.mem_append_right _ mem))
      (fun x mem => ?_) ?_ (by omega) fit (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · obtain ⟨i, chunk⟩ := chunks x (.tail _ mem)
      have at_ : (x.box, 24) ∈ chunkRanges cs := List.mem_flatMap.mpr ⟨x, mem, .head _⟩
      exact ⟨i, chunk.same fun y hit =>
        (same _ at_ y hit).trans ((bytes _ at_ y hit).trans (kept _ at_ y hit))⟩
    · rwa [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]
    all_goals try rw [BitVec.ofNat_add j 1]
    case refine_9 => xgo_midway
    all_goals x_fact

set_option maxRecDepth 65536 in
/-- The function gives the script buffer at RAX away. -/
theorem leads_release (rt : Runtime G) (pools : ScriptPools G pool) (gl : PoolGlobals G S pool)
    {s : Arena} (code : Linked G.p BtcdDecodeAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 8), (r 0, 72), (s.array, 8 * s.room)]
      (chunkRanges s.chunks) (G.deep + 88 + 64) (9 * G.fee))
    (able : ∀ t ∈ chunkRanges s.chunks, Able G.base S t)
    (pairs : (chunkRanges s.chunks).Pairwise Apart)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8)) (arena : ArenaAt G.base m (r 0) s)
    (chunks : ∀ c ∈ s.chunks, ∃ i, ChunkAt G.base m c i) (off : Off G.base (r 0, 72))
    (off' : Off G.base (s.array, 8 * s.room))
    (far : ∀ t ∈ chunkRanges s.chunks, Off G.base t) :
    Leads G.p G.lib ⟨btcdAMD64ArenaReleaseBase, r, f, m, fs⟩
      (Gave G ⟨btcdAMD64ArenaReleaseBase, r, f, m, fs⟩ [(r 4 + 8#64, 8)]
        ((r 0, 72) :: (s.array, 8 * s.room) :: chunkRanges s.chunks) (9 * G.fee)
          fun _ _ => True) := by
  have self : Owned (reads G.p) (writes G.p) 8 (r 0, 72) := arena.self
  have slots : Owned (reads G.p) (writes G.p) 8 (s.array, 8 * s.room) := arena.slots
  have alive := arena.alive
  have ptr := arena.ptr
  have count := arena.count
  have cap := arena.cap
  have few := climbs_few arena.climbs
  have owned := ready.pool (l := []) (hs := chunkRanges s.chunks) (n := 64)
    (sp := r 4 + 18446744073709551552#64) able
    (fun t mem => off_return ready (far t mem)) (by omega) (by
      rw [BitVec.sub_eq_add_neg]
      rfl)
  replace ready := ready.known (l := []) (hs := chunkRanges s.chunks)
  refine Leads.mono ?_ fun _ (h : Gave G _ ([(r 4 + 8#64, 8), (r 0, 72),
    (s.array, 8 * s.room)] ++ chunkRanges s.chunks) _ _ _ _) =>
    h.narrow fun x one two => outside_iff.mpr fun t mem => ?_
  · xgo_start 56
    xgo_run 84
    refine leads_releaseLoop rt pools gl ready self slots arena.few spill off off' ?_ ?_ ?_ ?_ ?_
      (len := s.chunks.length) s.chunks 0 _ _ _ _ _ _ _ code
      (now.widen.stores ?_)
      (owned.stores (w := [(r 4 + 18446744073709551552#64, 64), (r 4 + 8#64, 8)])
        (List.forall_mem_cons.mpr ⟨now.able _ (.head _),
          List.forall_mem_singleton.mpr (now.able _ (.tail _ (.head _)))⟩) ?_)
      pairs far (fun c mem => ?_) ?_
      (Nat.zero_add _) arena.fit ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    iterate 7 region
    · obtain ⟨i, chunk⟩ := chunks c mem
      have at_ : (c.box, 24) ∈ chunkRanges s.chunks := List.mem_flatMap.mpr ⟨c, mem, .head _⟩
      exact ⟨i, chunk.same (owned.same
        (w := [(r 4 + 18446744073709551552#64, 64), (r 4 + 8#64, 8)])
        (by simp only [List.cons_append, List.nil_append]; region) (by region) _ at_)⟩
    · rw [Nat.mul_zero, BitVec.add_zero]
      exact boxes_at (arena.same (by region) (by region)).items
    · have := Nat.mul_le_mul_left (2 * G.fee) few
      omega
    case refine_17 => xgo_midway
    case refine_18 => rfl
    all_goals x_fact
  · rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact outside_iff.mp one _ (.head _)
      · exact outside_iff.mp two t (List.mem_append_left (chunkRanges s.chunks) mem)
    · exact outside_iff.mp two t (.tail _ (.tail _ mem))

end BtcLean.Impl.ISA.X86.BtcdDecode
