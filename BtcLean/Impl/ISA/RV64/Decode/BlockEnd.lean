import BtcLean.Impl.ISA.RV64.Decode.BlockHeld
import BtcLean.Impl.ISA.RV64.Decode.BlockTail
import BtcLean.Impl.ISA.RV64.Decode.ReleaseArena

/-!
  # The end of btcd's block reader

  Checked claims:

  * `leads_blockTxEnd`, `leads_blockDone`: the function gives both of its buffers back and returns
    its result. The block and its objects stay as they are.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {pool : Nat → Word}

/-- What the function returns to its caller: the array, the area of the caller, the block, the
reader and the objects of the transactions. -/
abbrev blockKept (r : Nat → Word) (d : Word) (n : Nat) (N : List (Word × Nat)) :
    List (Word × Nat) := [(d, 8 * n), (r 2 + 8#64, 32), (r 10, 128), (r 12, 40)] ++ N

/-- The code at `o` gives both buffers back and returns the error `e`. -/
def BlockEnd (G : Program) (S : Given) (pool : Nat → Word) (o : Word)
    (e : (Nat → Word) → Word) : Prop :=
  ∀ (r u : Nat → Word) (m₀ m M : Memory) (p a d : Word) (cost₀ cost k n : Nat) (s : Arena)
    (ws given N : List (Word × Nat)) (out : (Nat → Word) → Memory → Prop),
    BlockLibrary G S pool →
    Ready G S r m₀ (blockRanges r) [] (blockDepth G + 296) cost₀ →
    BlockHeld G S r m₀ ⟨r 2, ws, cost, M⟩ given p a d n s N k m → 10 * G.fee ≤ k →
    u 2 = r 2 + 18446744073709551320#64 → u 27 = G.thread →
    (∀ q heap, q 10 = e u → Still S.I S.start heap → (∀ s ∈ blockKept r d n N, Same s m heap) →
      (∀ s ∈ blockKept r d n N, ∀ x, Hits s x → G.heap.live heap x) → out q heap) →
    Leads G.p G.lib ⟨btcdRV64BlockDecodeBase + o, u, m⟩
      (Gave G ⟨btcdRV64BlockDecodeBase, r, M⟩ ws given cost out)

set_option hygiene false in
/-- The steps of `BlockEnd` in one window of the code. -/
macro (name := blockEnd) "block_end " w:term:max tail:term : tactic => `(tactic| (
  intro r u m₀ m M p a d cost₀ cost k n s ws given N out lib ready held paid u2 u27 next
  have near := $w (held.vars.code .blockDecode)
  have off := held.off ready.world
  obtain ⟨now, hold, pairs, fresh, first, cover, vars, loop, arena, chunks, buf, slots, apart₁,
    apart₂, apart₃⟩ := held
  have ⟨code, jumps, _, _, _, _, _, _, _, _, _, _, _, _⟩ := vars
  have ⟨_, _, release, held', starts⟩ := loop
  have rt := lib.rt
  have room := ready
  unfold blockRanges blockDepth txDepth at room
  unfold blockOwn blockFrame blockRanges blockDepth txDepth at now
  unfold blockOwn blockFrame blockRanges at hold
  unfold blockFrame blockRanges at apart₁ apart₂ apart₃
  go_rest 296
  go_run
  obtain ⟨front, others⟩ := hold.split
  obtain ⟨one, two⟩ := Pool.split (hs := [(s.array, 8 * s.room)]) (ks := chunkRanges s.chunks) front
  have pairs₁ := (List.pairwise_append.mp pairs).1
  have chain := two.more (qs := [(s.array, 8 * s.room)]) fun t mem =>
    List.forall_mem_singleton.mpr ((List.pairwise_cons.mp pairs₁).1 t mem).symm
  have taken := now.take one
  simp only [List.cons_append, List.nil_append] at taken chain
  have apart₄ := one.away _ (.head _)
  have both : Now G S ⟨r 2, ws, cost, M⟩ (r 2 + 18446744073709551320#64)
      (G.deep + 48 + 64 + 152 + 176 + 80 + 480)
      ([(r 2 + 18446744073709551320#64, 296)] ++
        [(a, 72), (p, 8), (d, 8 * n), (r 2 + 8#64, 32), (r 10, 128), (r 12, 40)])
      ([(r 2 + 18446744073709551320#64, 296)] ++
        [(a, 72), (p, 8), (d, 8 * n), (r 2 + 8#64, 32), (r 10, 128), (r 12, 40)]) [] k m := by
    refine now.less ?_ ?_ ?_ le_rfl le_rfl <;>
      (try simp only [List.cons_append, List.nil_append]) <;> region
  have mine := both.pool (by
    simp only [List.forall_mem_cons]
    exact ⟨by region, by region, by region, by region, by region, by region,
      fun _ mem => nomatch mem⟩)
  have whole : Pool G S ⟨r 2, ws, cost, M⟩ (r 2 + 18446744073709551320#64)
      [(r 2 + 18446744073709551320#64, 296)]
      (((a, 72) :: arenaRanges s) ++ ((p, 8) :: blockKept r d n N)) m :=
    (mine.join (hold.less (by region))).over fun q mem x hit => ⟨q, by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      tauto, hit⟩
  have far : ∀ q ∈ (a, 72) :: arenaRanges s, Away q ((p, 8) :: blockKept r d n N) := by
    intro q mem u at_
    have cases_ : u ∈ [(p, 8), (d, 8 * n), (r 2 + 8#64, 32), (r 10, 128), (r 12, 40)] ∨ u ∈ N := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at at_ ⊢
      tauto
    rcases List.mem_cons.mp mem with rfl | mem
    · rcases cases_ with near | away
      · have close : Away (a, 72) [(p, 8), (d, 8 * n), (r 2 + 8#64, 32), (r 10, 128),
          (r 12, 40)] := by region
        exact close u near
      · exact (others.away u away _ (.tail _ (.head _))).symm
    · rcases cases_ with near | away
      · refine front.away q mem u ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at near ⊢
        rcases near with near | near | near | near | near
        · exact .inr (.inr (.inl near))
        · exact .inl near
        · exact .inr (.inr (.inr (.inr (.inl near))))
        · exact .inr (.inr (.inr (.inr (.inr (.inl near)))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr near)))))
      · exact (List.pairwise_append.mp pairs).2.2 q mem u away
  refine leads_hold hold now (by region) (by region) fun hold₂ now₂ saved => ?_
  clear hold₂ now₂
  refine leads_give (gs := (a, 72) :: arenaRanges s) (hs := (p, 8) :: blockKept r d n N)
    (given' := [(p, 8)]) both.drop_pool whole far
    (leads_releaseArena (s := s) (a := a) rt lib.pools lib.pg jumps code
      (taken.ready_pool (qs := [(r 2 + 18446744073709551480#64, 16)]) chain ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_) ?_ ?_ ?_ chain.able (List.pairwise_cons.mp pairs₁).2 ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_ ?_
          ?_ ?_ ?_ ?cover ?_ ?rest
  case cover =>
    intro x use out
    have old := outside_iff.mp (cover x use out)
    refine outside_iff.mpr fun q mem => old q ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    tauto
  case rest =>
    intro q heap top thread now' still spares hold' bytes _ frozen
    rv_transport frozen
    simp only [↓readPut]
    have lower : Same (r 2 + 8#64, 32) m heap := bytes _ (.tail _ (.tail _ (.head _)))
    refine $tail r q m₀ heap heap p _ cost₀ _ _ _ _ _ _ _ lib (vars.same code jumps (by region)
      (by region) (by region) (by region) (by region) lower) ready now' hold' ?_ buf
        (off _ (.tail _ (.tail _ (.head _)))) ?_ ?_ (by omega) top thread
          fun w heap' w10 still same live => next w heap' w10 still
            (fun t mem x hit => (same t mem x hit).trans (bytes t (.tail _ mem) x
            hit)) live
    · intro t mem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with (rfl | rfl | rfl | rfl) | mem
      · region
      · region
      · region
      · region
      · exact (others.away t mem _ (.tail _ (.tail _ (.head _)))).symm
    · exact fun x _ out => outside_iff.mp out _ (.head _)
    · rv_fact
  all_goals try (first | (rv_fact; done) | (go_side; done))
  · intro t mem x hit other
    simp only [↓readPut] at other
    exact two.away t mem (r 2 + 18446744073709551320#64, 296) (by simp) x hit
      ((by region : Part (r 2 + 18446744073709551480#64, 16) (r 2 + 18446744073709551320#64, 296))
        x other)
  · exact arena.same (by region) (saved _ (.head _))
  · intro c mem
    obtain ⟨i, chunk⟩ := chunks c mem
    exact ⟨i, chunk.same (saved _ (List.mem_append_left _ (.tail _
      (List.mem_flatMap.mpr ⟨c, mem, .head _⟩))))⟩
  · exact off _ (.tail _ (.head _))
  · exact off _ (.tail _ (.tail _ (.tail _ (.head _))))
  · exact fun t mem => off t (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_left _ mem)))))
  · intro t mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact off _ (.tail _ (.head _))
    · exact off t (.tail _ (.tail _ (.tail _ (List.mem_append_left _ mem))))
  · exact fun _ out _ => out))

set_option maxRecDepth 65536 in
/-- The end after an error of a transaction. -/
theorem leads_blockTxEnd : BlockEnd G S pool 870#64 (· 10) := by
  block_end (blockTxEnd.loaded) leads_tailTx

set_option maxRecDepth 65536 in
/-- The end without an error. -/
theorem leads_blockDone : BlockEnd G S pool 918#64 fun _ => 0#64 := by
  block_end (blockDone.loaded) leads_tailDone

end BtcLean.Impl.ISA.RV64.Decode
