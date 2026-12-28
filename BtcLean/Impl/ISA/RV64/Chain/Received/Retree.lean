import BtcLean.Impl.ISA.RV64.Chain.MostWork.SelectionAt
import BtcLean.Impl.ISA.RV64.Chain.Since

/-!
  # New fields in an entry that is not a candidate

  `ReceivedBlockTransactions` changes the number of transactions, the arrival number and the
  status of entries. These entries are not candidates, so the order of the candidates stays.

  Checked claims:
  * `SelectionAt.retree`: the state of the chain selection survives the change, with the new
    fields of the entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {ok : Word → Prop} {H : Heap ok} {S : Word × Nat} {K : ChainPlace}
  {V : ChainView} {e x : Word} {m heap : Memory} {E : BlockTree}

/-- The state of the chain selection with the new fields `E` and the status `x` of the entry
`e`. -/
theorem SelectionAt.retree (h : SelectionAt p H S K V m) (known : e ∈ K.known)
    (other : e ∉ V.tips.list.map V.key) (work : E.ranks.work = K.tree.ranks.work)
    (prev : E.prev = K.tree.prev) (height : E.height = K.tree.height)
    (txs : ∀ a ≠ e, E.txs a = K.tree.txs a) (turn : ∀ a ≠ e, E.ranks.turn a = K.tree.ranks.turn a)
    (stores : Changes [(e, 152)] m heap) (entry : TreeEntryAt p E x e heap) :
    SelectionAt p H S { K with tree := E }
      { V with status := fun a => if a = e then x else V.status a } heap := by
  have ⟨state, array, worst, tips, changed, entries⟩ :
      Apart (e, 152) (K.state + 72#64, 32) ∧ Apart (e, 152) (V.array, 8 * V.active.length) ∧
        Apart (e, 152) (K.chainman + 24#64, 8) ∧
          (∀ q ∈ setParts (K.state + 160#64) V.tips.list, Apart (e, 152) q) ∧
            (∀ q ∈ setParts (K.manager + 128#64) V.changed.list, Apart (e, 152) q) ∧
              ∀ a ∈ K.known, a ≠ e → Apart (e, 152) (a, 152) := by
    have apart := h.apart
    simp only [selectionParts, List.pairwise_cons, List.pairwise_append, List.forall_mem_cons,
      List.forall_mem_append, List.forall_mem_map] at apart
    obtain ⟨_, ⟨_, _, _, _, c1⟩, ⟨_, _, _, c2⟩, ⟨_, _, c3⟩, _, ⟨_, pairs, c4⟩, c5⟩ := apart
    refine ⟨(c1 e known).symm, (c2 e known).symm, (c3 e known).symm,
      fun q mem => (c5 q mem).2 e known |>.symm, fun q mem => (c4 q mem e known).symm,
      fun a mem ne => ?_⟩
    have turns : Std.Symm fun a b : Word => Apart (a, 152) (b, 152) := ⟨fun _ _ gap => gap.symm⟩
    exact (List.pairwise_map.mp pairs).forall known mem ne.symm
  have since : Since H [] [(e, 152)] 0 m heap := .changes stores (List.forall_mem_singleton.mpr
    (h.used (e, 152) (by simp [selectionParts, known])))
  have keep (q : Word × Nat) (gap : Apart (e, 152) q) : Copy m heap q.1 q.1 q.2 :=
    changes_copy stores (List.forall_mem_singleton.mpr gap)
  have field (o : Nat) (fit : o + 8 ≤ 32) :
      readLE heap (K.state + 72#64 + BitVec.ofNat 64 o) 8 =
        readLE m (K.state + 72#64 + BitVec.ofNat 64 o) 8 :=
    read_copied (keep (_, 8) (state.mono_right (.at_ (s := (K.state + 72#64, 32))
      (BitVec.ofNat 64 o) 8 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact fit))))
  refine
    { tips := h.tips.since since (List.forall_mem_singleton.mpr tips)
      sorted := ?_
      count := ?_
      known := h.known
      changed := h.changed.since since (List.forall_mem_singleton.mpr changed)
      entries := fun a mem => ?_
      fields := h.fields
      manager := ?_, chainman := ?_, first := ?_, last := ?_
      short := h.short
      array := h.array
      items := fun i a at_ => ?_
      slot := h.slot
      worst := ?_
      worstAt := h.worstAt
      used := fun q mem => since.owned (h.used q mem)
      apart := h.apart }
  · refine h.sorted.imp_of_mem fun {a b} one two less => ?_
    have ne (c : Word) (mem : c ∈ V.tips.list) : V.key c ≠ e := fun same =>
      other (List.mem_map.mpr ⟨c, mem, same⟩)
    unfold Ranks.Less at less ⊢
    change E.ranks.work _ < E.ranks.work _ ∨ _
    rwa [work, turn _ (ne a one), turn _ (ne b two)]
  · have part : Part (K.state + 192#64, 8) (K.state + 160#64, 40) := by
      rw [show K.state + 192#64 = K.state + 160#64 + 32#64 by bv_omega]
      exact .at_ (s := (K.state + 160#64, 40)) 32#64 8 (Nat.le_of_ble_eq_true rfl)
    exact (read_copied (keep (_, 8) ((tips _ (.head _)).mono_right part))).trans h.count
  · by_cases same : a = e
    · subst same
      simpa using entry
    · have old := h.entries a mem
      have gap := entries a mem same
      have part := keep (a, 152) gap
      have new : TreeEntryAt p E (V.status a) a heap := by
        have front : Copy m heap a a 88 := copy_head part (Nat.le_of_ble_eq_true rfl : 88 ≤ 152)
        have back := copy_slice (o := 92) (k := 60) part (Nat.le_of_ble_eq_true rfl : 92 + 60 ≤ 152)
        have status := copy_slice (o := 88) (k := 4) part (Nat.le_of_ble_eq_true rfl : 88 + 4 ≤ 152)
        have kept := old.copied front back (y := V.status a)
          ((read_copied status).trans old.status)
        refine
          { shown := kept.shown
            own := kept.own
            prev := by rw [prev]; exact kept.prev
            height := by rw [height]; exact kept.height
            txs := by rw [txs a same]; exact kept.txs
            status := kept.status
            rank := ⟨kept.rank.shown, by rw [work]; exact kept.rank.work,
              by rw [turn a same]; exact kept.rank.turn⟩ }
      simpa [same] using new
  · have := field 0 (by decide)
    rw [show K.state + 72#64 + BitVec.ofNat 64 0 = K.state + 72#64 from BitVec.add_zero _] at this
    exact this.trans h.manager
  · have := field 8 (by decide)
    rw [show K.state + 72#64 + BitVec.ofNat 64 8 = K.state + 80#64 by bv_omega] at this
    exact this.trans h.chainman
  · have := field 16 (by decide)
    rw [show K.state + 72#64 + BitVec.ofNat 64 16 = K.state + 88#64 by bv_omega] at this
    exact this.trans h.first
  · have := field 24 (by decide)
    rw [show K.state + 72#64 + BitVec.ofNat 64 24 = K.state + 96#64 by bv_omega] at this
    exact this.trans h.last
  · have lt : i < V.active.length := (List.getElem?_eq_some_iff.mp at_).1
    have short := h.short
    have part : Part (V.array + BitVec.ofNat 64 (8 * i), 8) (V.array, 8 * V.active.length) :=
      .at_ (s := (V.array, 8 * V.active.length)) (BitVec.ofNat 64 (8 * i)) 8 (by
        change (BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ 8 * V.active.length
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    exact (read_copied (keep (_, 8) (array.mono_right part))).trans (h.items i a at_)
  · exact (read_copied (keep (_, 8) worst)).trans h.worst

end BtcLean.Impl.ISA.RV64.Chain
