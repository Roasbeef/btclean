import BtcLean.Impl.ISA.RV64.Chain.MostWork.SelectionStep
import BtcLean.Impl.ISA.RV64.Chain.Tips.TipJoined

/-!
  # A new candidate in the state of Core's chain selection on RV64

  Checked claims:
  * `SelectionAt.added`: the state has the new candidate, and the rest of it is as before.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {S Q : Word × Nat} {K : ChainPlace}
  {V : ChainView} {k : Word} {m heap : Memory}

/-- The state `W` comes from the state `V`. The known entry `k` is a candidate. -/
def WithTip (H : Heap (Data p)) (V : ChainView) (k : Word) (m : Memory) (W : ChainView) : Prop :=
  ∃ T key, W = { V with tips := T, key := key } ∧ (k ∈ V.tips.list.map V.key ∧ T = V.tips ∧
    key = V.key ∨ k ∉ V.tips.list.map V.key ∧ Extended H m V.tips V.key k T key)

/-- The candidates are the old ones and `k`. -/
theorem WithTip.mem {W : ChainView} (h : WithTip H V k m W) (e : Word) :
    e ∈ W.tips.list.map W.key ↔ e = k ∨ e ∈ V.tips.list.map V.key := by
  obtain ⟨T, key, rfl, ⟨mem, rfl, rfl⟩ | ⟨_, perm, _⟩⟩ := h
  · exact ⟨.inr, fun one => one.elim (fun same => same ▸ mem) id⟩
  · exact perm.mem_iff.trans List.mem_cons

/-- The new node was not in use at an earlier time either. -/
theorem WithTip.since {W : ChainView} {T : List (Word × Nat)} {c : Nat} (h : WithTip H V k heap W)
    (step : Since H [] T c m heap) : WithTip H V k m W := by
  obtain ⟨T, key, same, answer⟩ := h
  exact ⟨T, key, same, answer.imp_right fun ⟨out, new⟩ => ⟨out, new.since step⟩⟩

/-- The program adds the known entry `k` to the set of candidates. -/
theorem SelectionAt.added (h : SelectionAt p H S K V m) (part : Part Q S) (mem : k ∈ K.known)
    (more : TipAdded p H (K.state + 160#64) V.tips V.key K.tree.ranks k
      (Q :: setParts (K.state + 160#64) V.tips.list) m heap) :
    ∃ W, WithTip H V k m W ∧ SelectionAt p H S K W heap ∧
      Since H [] (Q :: setParts (K.state + 160#64) V.tips.list) 1 m heap := by
  obtain ⟨T, key, answer, tips, sorted, count, step⟩ := more
  refine ⟨_, ⟨T, key, rfl, answer⟩, ?_, step⟩
  obtain ⟨_, _, s3, s4, s5, s6⟩ := h.below
  obtain ⟨b1, _, _, b4, _, _⟩ := h.beside
  have joined : ∀ y ∈ T.list, y ∈ V.tips.list ∨ Unused H m (y, 40) := by
    rcases answer with ⟨_, rfl, _⟩ | ⟨_, _, a, perm, fresh⟩
    · exact fun y inside => .inl inside
    · intro y inside
      rcases List.mem_cons.mp (perm.mem_iff.mp inside) with rfl | old
      · exact .inr fresh
      · exact .inl old
  have known : ∀ x ∈ T.list, key x ∈ K.known := by
    intro x inside
    rcases answer with ⟨_, rfl, rfl⟩ | ⟨_, perm, _⟩
    · exact h.known x inside
    · rcases List.mem_cons.mp (perm.mem_iff.mp (List.mem_map_of_mem inside)) with same | old
      · exact same ▸ mem
      · obtain ⟨y, one, same⟩ := List.mem_map.mp old
        exact same ▸ h.known y one
  have copy {a : Word} {n : Nat} (own : H.Owned m a n) (one : Apart S (a, n))
      (two : ∀ q ∈ setParts (K.state + 160#64) V.tips.list, Apart q (a, n)) :
      Copy m heap a a n := step.copy own (List.forall_mem_cons.mpr ⟨one.mono part, two⟩)
  have status {e : Word} : Part (e + 88#64, 4) (e, 152) :=
    .at_ (s := (e, 152)) 88#64 4 (Nat.le_of_ble_eq_true rfl)
  refine h.moved (T := T) (tip := key) (D := V.changed) (key := V.changedKey) (s := V.status)
    (best := V.worst) step ?_ (by simp) tips joined sorted known
    (by rwa [BitVec.add_assoc] at count) (h.changed.since step ?_) (fun y mem => .inl mem) ?_
    (fun e mem => ?_) ?_ h.worstAt
  · refine List.forall_mem_cons.mpr ⟨fun f still => (h.still S (.head _) f still).mono part,
      fun q mem => h.still q ?_⟩
    simp only [movingParts, List.mem_cons, List.mem_append]
    exact .inr (.inr (.inl mem))
  · exact List.forall_mem_cons.mpr ⟨fun r own => (s5 r own).mono part, fun q mem r own =>
      (b4 q mem).1 r own⟩
  · intro q mem r own
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (b4 _ (.head _)).1 r own
    · obtain ⟨y, one, rfl⟩ := List.mem_map.mp mem
      rcases joined y one with old | fresh
      · exact (b4 _ (node_part old)).1 r own
      · exact fresh.apart (h.changed.used r own)
  · have := copy (used_part (h.used (e, 152) (by simp [selectionParts, mem])) status)
      ((s6 e mem).mono_right status) fun q inside => ((b4 q inside).2 e mem).mono_right status
    have old := (h.entries e mem).status
    rv_fact
  · have : Copy m heap (K.chainman + 24#64) (K.chainman + 24#64) 8 :=
      copy (h.used (K.chainman + 24#64, 8) (by simp [selectionParts])) s3
        fun q inside => (b1 q inside).symm
    have old := h.worst
    rv_fact

end BtcLean.Impl.ISA.RV64.Chain
