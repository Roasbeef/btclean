import BtcLean.Impl.ISA.RV64.Chain.Active.PruneTips
import BtcLean.Impl.ISA.RV64.Chain.Step.Moved
import BtcLean.Impl.ISA.RV64.Chain.Step.NodeRest

/-!
  # The memory of a node in Core on RV64

  Checked claims:
  * `FullNode.aside`: the node survives a step on the free part of the stack and in memory of the
    caller.
  * `FullNode.shift`: another range can be the free part of the stack.
  * `FullNode.pruned`: `PruneBlockIndexCandidates` leads to a node with fewer candidates.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {W : NodeRest H} {K : ChainPlace} {i : Stage}
  {V : ChainView} {R S : List (Word × Nat)} {Q Q' : Word × Nat} {m heap : Memory} {c : Nat}
  {T : Shape} {k : Word} {r : Nat → Word}

/-- The ranges of the chain selection without the stack. -/
abbrev chainParts (K : ChainPlace) (V : ChainView) : List (Word × Nat) :=
  (K.state + 72#64, 32) :: (V.array, 8 * V.active.length) :: (K.chainman + 24#64, 8) ::
    (setParts (K.state + 160#64) V.tips.list ++
      (setParts (K.manager + 128#64) V.changed.list ++ K.known.map (·, 152)))

/-- The ranges of the node. -/
abbrev nodeParts (K : ChainPlace) (V : ChainView) (R : List (Word × Nat)) : List (Word × Nat) :=
  chainParts K V ++ R

/-- The chain selection of the node has the state `V`, and the rest of the node is in the ranges
`R`. A function may use the range `Q` as its stack. -/
structure FullNode (p : Permissions) (H : Heap (Data p)) (W : NodeRest H) (K : ChainPlace)
    (i : Stage) (V : ChainView) (R : List (Word × Nat)) (Q : Word × Nat) (m : Memory) : Prop where
  /-- The chain selection. -/
  chain : SelectionAt p H Q K V m
  /-- The best failed entry is known. -/
  blame : V.worst = 0#64 ∨ V.worst ∈ K.known
  /-- The rest of the node. -/
  rest : W.Holds i V R m
  /-- Its ranges are in use. -/
  used : ∀ q ∈ R, H.Owned m q.1 q.2
  /-- They are apart from the chain selection and the stack. -/
  clear : ∀ q ∈ R, ∀ s ∈ Q :: chainParts K V, Apart s q

/-- The ranges of the node are in use. -/
theorem FullNode.owned (h : FullNode p H W K i V R Q m) :
    ∀ q ∈ Q :: nodeParts K V R, H.Owned m q.1 q.2 := by
  refine List.forall_mem_cons.mpr ⟨h.chain.used Q (.head _), fun q mem => ?_⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact h.chain.used q (.tail _ mem)
  · exact h.used q mem

/-- The stack is apart from the node. -/
theorem FullNode.below (h : FullNode p H W K i V R Q m) : ∀ q ∈ nodeParts K V R, Apart Q q := by
  intro q mem
  rcases List.mem_append.mp mem with mem | mem
  · exact (List.pairwise_cons.mp h.chain.apart).1 q mem
  · exact h.clear q mem Q (.head _)

/-- The node survives a step on the stack and in memory of the caller. -/
theorem FullNode.aside (h : FullNode p H W K i V R Q m) (step : Since H [] S c m heap)
    (inside : ∀ q ∈ S, Part q Q ∨ ∀ r ∈ Q :: nodeParts K V R, Apart q r) :
    FullNode p H W K i V R Q heap := by
  refine ⟨h.chain.aside step fun q mem => (inside q mem).imp_right fun gap r mem' => gap r ?_,
    h.blame, W.kept h.rest step (by simp) fun s mem q own => ?_, fun q mem =>
      step.owned (h.used q mem), h.clear⟩
  · rcases inside s mem with part | gap
    · exact (h.clear q own Q (.head _)).mono part
    · exact gap q (.tail _ (List.mem_append_right _ own))
  · exact (List.sublist_append_left (Q :: chainParts K V) R).mem mem'

/-- Another range can be the stack. -/
theorem FullNode.shift (h : FullNode p H W K i V R Q m) (own : H.Owned m Q'.1 Q'.2)
    (gap : ∀ q ∈ nodeParts K V R, Apart Q' q) : FullNode p H W K i V R Q' m := by
  refine ⟨{ h.chain with
    worstAt := fun some => ⟨(h.chain.worstAt some).1, ?_⟩
    used := List.forall_mem_cons.mpr ⟨own, (List.forall_mem_cons.mp h.chain.used).2⟩
    apart := List.pairwise_cons.mpr ⟨fun q mem => gap q (List.mem_append_left _ mem),
      (List.pairwise_cons.mp h.chain.apart).2⟩ }, h.blame, h.rest, h.used, fun q mem =>
      List.forall_mem_cons.mpr ⟨gap q (List.mem_append_right _ mem), fun s own =>
        h.clear q mem s (.tail _ own)⟩⟩
  refine (gap (V.worst, 152) (by simp [h.blame.resolve_left some])).mono_right ?_
  exact .at_ (s := (V.worst, 152)) 40#64 32 (Nat.le_of_ble_eq_true rfl)

/-- `PruneBlockIndexCandidates` removes candidates. -/
theorem FullNode.pruned (h : FullNode p H W K i V R Q m)
    (part : Part (r 2 - 4176#64, 4176) Q) (done : Pruned p H Q K V k r m T heap) :
    FullNode p H W K i { V with tips := T } R Q heap ∧
      Moved H (Q :: nodeParts K V R) 0 m heap (nodeParts K { V with tips := T } R) := by
  obtain ⟨here, xs, split, _, step⟩ := done
  have set (q : Word × Nat) (mem : q ∈ setParts (K.state + 160#64) V.tips.list) :
      q ∈ chainParts K V := by simp only [List.mem_cons, List.mem_append]; exact .inr (.inr
        (.inr (.inl (by simpa using mem))))
  have gone : ∀ b ∈ xs.map (·, 40), 0 < b.2 ∧ b ∈ chainParts K V := by
    refine List.forall_mem_map.mpr fun x mem => ⟨Nat.succ_pos 39, set _ (node_part ?_)⟩
    rw [split]
    exact List.mem_append_left _ mem
  have inside : ∀ q ∈ xs.map (·, 40) ++ pruneParts K V r, ∃ s ∈ Q :: chainParts K V, Part q s := by
    refine List.forall_mem_append.mpr ⟨fun q mem => ⟨q, .tail _ (gone q mem).2, .refl⟩,
      List.forall_mem_cons.mpr ⟨⟨Q, .head _, part⟩, fun q mem =>
        ⟨q, .tail _ (set q mem), .refl⟩⟩⟩
  have off : ∀ s ∈ xs.map (·, 40) ++ pruneParts K V r, ∀ q ∈ R, Apart s q := fun s mem q own =>
    have ⟨t, other, part⟩ := inside s mem
    (h.clear q own t other).mono part
  have fewer : ∀ q ∈ chainParts K { V with tips := T }, q ∈ chainParts K V := by
    intro q mem
    have sub : T.list.Sublist V.tips.list := by
      rw [split]
      exact List.sublist_append_right _ _
    simp only [List.mem_cons, List.mem_append] at mem ⊢
    refine mem.imp_right fun mem => mem.imp_right fun mem => mem.imp_right fun mem =>
      mem.imp_left fun mem => ?_
    exact ((sub.map fun x => (x, 40)).cons_cons (K.state + 160#64, 40)).mem mem
  refine ⟨⟨here, h.blame, W.tips T (W.kept h.rest step (fun b mem => (gone b mem).1) off),
    fun q mem i lt => step.used _ (h.used q mem i lt) (outside_iff.mpr fun b own hit =>
      off b (List.mem_append_left _ own) q mem _ hit (hits_offset lt)), fun q mem =>
        List.forall_mem_cons.mpr ⟨h.clear q mem Q (.head _), fun s own =>
          h.clear q mem s (.tail _ (fewer s own))⟩⟩,
    step.moved (fun b mem => (gone b mem).1) (fun q mem => ?_) fun b mem => .inl ⟨b, .tail _ ?_,
      .refl⟩⟩
  · obtain ⟨s, own, part⟩ := inside q mem
    exact ⟨s, (List.sublist_append_left (Q :: chainParts K V) R).mem own, part⟩
  · exact (List.mem_append.mp mem).elim (fun mem => List.mem_append_left _ (fewer b mem))
      fun mem => List.mem_append_right _ mem

end BtcLean.Impl.ISA.RV64.Chain
