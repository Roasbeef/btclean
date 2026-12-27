import BtcLean.Impl.ISA.RV64.Decode.BlockHeld
import BtcLean.Impl.ISA.RV64.Decode.MadeWhole

/-!
  # The block reader's objects behind a transaction

  Checked claims:

  * `BlockHeld.allowed`: the function may give its old and its new buffers away.
  * `BlockHeld.swap`: after a call of the transaction reader, the function owns the new script
    buffer, the new transaction and all older objects.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

variable {G : Program} {S : Given} {r : Nat → Word} {m₀ m m' heap : Memory} {A A' : Activation}
  {given : List (Word × Nat)} {p a d x sp : Word} {n : Nat} {s t : Arena} {N N' : List (Word × Nat)}
  {depth k k₁ k' : Nat} {w l w' l' n₁ : List (Word × Nat)}

/-- A new object was not in use at the start. -/
private theorem BlockHeld.early (h : BlockHeld G S r m₀ A given p a d n s N k m)
    (grown : ∀ y, G.heap.live A.mem y → G.heap.live m' y) {q : Word × Nat}
    (fresh : Fresh G m' heap (arenaRanges s) q) : Fresh G m₀ heap [] q := fun y hit => by
  refine ⟨(fresh y hit).1, (fresh y hit).2.1, (fresh y hit).2.2.1, fun use => ?_⟩
  obtain ⟨u, one, two⟩ := (fresh y hit).2.2.2 (grown y (h.first y use))
  exact (h.fresh u (.tail _ (.tail _ (.tail _ (List.mem_append_left _ one)))) y two).2.2.2 use

/-- The function may give its old and its new buffers away. -/
theorem BlockHeld.allowed (h : BlockHeld G S r m₀ A given p a d n s N k m)
    (grown : ∀ y, G.heap.live A.mem y → G.heap.live m' y)
    (made : ArenaMade G m' heap a (arenaRanges s) N' t) : ∀ y, G.heap.live A.mem y →
    ISA.Outside given y →
      ISA.Outside (arenaRanges s ++ (arenaRanges t ++ [(a, 72), (p, 8)])) y := by
  intro y use out
  have old := outside_iff.mp (h.cover y use out)
  refine outside_iff.mpr fun q mem hit => ?_
  rcases List.mem_append.mp mem with mem | mem
  · exact old q (List.mem_append_left _ mem) hit
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨u, one, two⟩ := (made.whole q (List.mem_append_left _ mem) y hit).2.2.2
      (grown y use)
    exact old u (List.mem_append_left _ one) two
  · exact old q (List.mem_append_right _ mem) hit

/-- After a call of the transaction reader, the function owns the new script buffer `t`, the
transaction at `x` with its objects `N'`, and all older objects. -/
theorem BlockHeld.swap (h : BlockHeld G S r m₀ A given p a d n s N k m)
    (was : Now G S A sp depth w l n₁ k₁ m') (new : (x, 64) ∈ n₁)
    (away : Away (x, 64) (blockOwn r p a d n))
    (kept : ∀ q ∈ N, ∀ y, Hits q y → G.heap.live m' y)
    (made : ArenaMade G m' heap a (arenaRanges s) N' t)
    (live : ∀ y, G.heap.live m' y → ISA.Outside (arenaRanges s) y → G.heap.live heap y)
    (start : A'.mem = heap)
    (now : Now G S A' (r 2 + 18446744073709551320#64) (blockDepth G)
      ((x, 64) :: blockOwn r p a d n) ((x, 64) :: blockOwn r p a d n) [] k' heap)
    (pool : Pool G S A' (r 2 + 18446744073709551320#64) ((x, 64) :: blockOwn r p a d n)
      (N ++ (arenaRanges t ++ N')) heap) (vars : BlockFrame G S r p heap)
    (loop : BlockVars r a n heap) :
    BlockHeld G S r m₀ A' (arenaRanges t ++ [(a, 72), (p, 8)]) p a d n t ((x, 64) :: (N' ++ N)) k'
      heap := by
  obtain ⟨pool₁, pool₂⟩ := pool.split
  have grown := was.live
  have made₁ := was.made _ new
  have less : Covered (blockOwn r p a d n) ((x, 64) :: blockOwn r p a d n) := fun q mem =>
    ⟨q, .tail _ mem, .refl⟩
  have outer : ∀ q ∈ N, ∀ y, Hits q y → ISA.Outside (arenaRanges s) y := fun q mem y hit =>
    outside_iff.mpr fun u one other =>
      (List.pairwise_append.mp h.pairs).2.2 u one q mem y other hit
  have cross : ∀ q ∈ arenaRanges t ++ N', ∀ u ∈ N, Apart q u := fun q one u two y hit other => by
    obtain ⟨v, three, four⟩ := (made.whole q one y hit).2.2.2
      (kept u two y other)
    exact outside_iff.mp (outer u two y other) v three four
  have order : ((x, 64) :: ((arenaRanges t ++ N') ++ N)).Perm
      (arenaRanges t ++ ((x, 64) :: (N' ++ N))) := by
    rw [List.append_assoc]
    exact List.perm_middle.symm
  refine {
    now := now.less less less (fun _ mem => nomatch mem) le_rfl le_rfl
    hold := ?_
    pairs := (order.pairwise_iff fun h => h.symm).mp (List.pairwise_cons.mpr ⟨?_, ?_⟩)
    fresh := ?_
    first := ?_
    cover := fun y _ out => out
    vars := vars
    loop := loop
    arena := made.at_
    chunks := made.chunks
    buf := h.buf
    slots := h.slots
    apart₁ := h.apart₁
    apart₂ := h.apart₂
    apart₃ := h.apart₃ }
  · have one := now.aside (hs := [(x, 64)]) (l' := blockOwn r p a d n)
      (fun q mem => ⟨q, List.mem_singleton.mp mem ▸ .head _, .refl⟩)
      (fun q mem => ⟨q, List.mem_singleton.mp mem ▸ .head _, .refl⟩)
      (List.forall_mem_singleton.mpr away)
    exact (one.join ((pool₂.less less).join (pool₁.less less))).over fun q mem y hit =>
      ⟨q, order.mem_iff.mpr mem, hit⟩
  · intro q mem
    rcases List.mem_append.mp mem with mem | mem
    · exact (pool₂.away q mem _ (.head _)).symm
    · exact (pool₁.away q mem _ (.head _)).symm
  · exact List.pairwise_append.mpr ⟨made.apart, (List.pairwise_append.mp h.pairs).2.1, cross⟩
  · intro q mem
    have own {q : Word × Nat} (one : q ∈ blockOwn r p a d n) (fresh : Fresh G m₀ m [] q) :
        Fresh G m₀ heap [] q := fresh.last (now.held q (.tail _ one))
    rcases List.mem_cons.mp mem with rfl | mem
    · exact own (.head _) (h.fresh _ (.head _))
    rcases List.mem_cons.mp mem with rfl | mem
    · exact own (.tail _ (.head _)) (h.fresh _ (.tail _ (.head _)))
    rcases List.mem_cons.mp mem with rfl | mem
    · exact own (.tail _ (.tail _ (.head _))) (h.fresh _ (.tail _ (.tail _ (.head _))))
    rcases List.mem_cons.mp (order.mem_iff.mpr mem) with rfl | mem
    · exact fun y hit => ⟨(made₁ y hit).1, (made₁ y hit).2.1, (now.held _ (.head _) y hit).live,
        fun use => (made₁ y hit).2.2.2 (h.first y use)⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact h.early grown (made.whole q mem)
    · exact (h.fresh q (.tail _ (.tail _ (.tail _ (List.mem_append_right _ mem))))).last
        (pool₁.held q mem)
  · intro y use
    rw [start]
    refine live y (grown y (h.first y use)) (outside_iff.mpr fun q mem hit => ?_)
    obtain ⟨_, no, _⟩ := (h.fresh q (.tail _ (.tail _ (.tail _ (List.mem_append_left _ mem)))) y
      hit).2.2.2 use
    cases no

end BtcLean.Impl.ISA.RV64.Decode
