import BtcLean.Impl.ISA.RV64.Chain.Tip.UndoFlush

/-!
  # The transactions of the block in Core's `DisconnectTip` on RV64

  The pool for the transactions of disconnected blocks has a limited size. A transaction that has to
  leave it also leaves the pool of waiting transactions, together with the transactions that
  depend on it.

  Checked claims:
  * `leads_undoPool`: the program adds the transactions of the block to the pool for disconnected
    blocks, and it removes the transactions that had to leave this pool.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H} {K : ChainPlace}
  {T : TipPlace} {cell d e s g w a x z : Word} {c most n : Nat} {m0 m mid heap : Memory}
  {r u : Nat → Word} {i : Stage} {V : ChainView} {R ts us bs cs D own : List (Word × Nat)}
  {xs ys : List Word} {f : TipPhase} {post : State → Prop}

/-- A vector survives if its ranges keep their bytes. -/
theorem RefVector.settled (h : RefVector p a bs xs m) (same : RangesKept H D m heap)
    (inside : ∀ q ∈ (a, 24) :: bs, q ∈ D) : RefVector p a bs xs heap := by
  have copy : Copy m heap a a 24 := same.copies _ (inside _ (.head _))
  have first : readLE heap a 8 = readLE m a 8 := by rv_fact
  have last : readLE heap (a + 8#64) 8 = readLE m (a + 8#64) 8 := by rv_fact
  refine ⟨h.object, by rw [last, first, h.last], h.small, fun j x at_ => ?_, h.apart⟩
  obtain ⟨shown, value, b, mem, part⟩ := h.items j x at_
  rw [first]
  exact ⟨shown, (read_copied (copy_part (same.copies b (inside b (.tail _ mem))) part)).trans
    value, b, mem, part⟩

/-- The other parts of the frame. -/
private abbrev front (r : Nat → Word) : List (Word × Nat) := [undoView r, undoLow r, undoPair r]

private abbrev back (r : Nat → Word) : List (Word × Nat) :=
  [undoBest r, undoHash r, (r 2 - 640#64, 64), (r 2 - 1048576#64, 3184)]

set_option maxRecDepth 65536 in
/-- The program removes one transaction. -/
private theorem evict_one (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e)
    (waiting : T.waiting ≠ 0#64) (enough : n + c ≤ undoRoom c most) (mem : x ∈ f.spare)
    (state : UndoState p lib H C K T cell r m i V R ts us f V own n mid)
    (regs : UndoRegs K w cell r e s g u) (u9 : u 9 = z)
    (shown : Shown p.readable 8 (z, 8)) (value : readLE mid z 8 = x)
    (next : ∀ q heap, UndoRegs K w cell r e s g q → UndoMore q u →
      UndoState p lib H C K T cell r m i V R ts us f V own (n + c) heap →
        RangesKept H own mid heap →
        Leads p lib ⟨coreRV64DisconnectTipBase + 1076#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64DisconnectTipBase + 1064#64, u, mid⟩ post := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  obtain ⟨⟨_, _, _, run⟩, _⟩ := id state
  have ⟨waitShown, wait⟩ := entry.calls.waits run.run.node
  rv_run code'
  exact leads_undoBare (s := s) (g := g) (w := w) (ret := coreRV64DisconnectTipBase + 1076#64)
    entry state (by undo_regs) (by rv_fact; rfl) (by decide) enough (fun _ _ _ ready =>
      entry.calls.evicts ready mem waiting (by rv_fact) (by rv_fact) (by rv_fact))
        fun q heap regs ⟨m9, m24, m25, m26⟩ state _ settled => next q heap regs
          ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ state settled

set_option maxRecDepth 65536 in
/-- The program removes the transactions with the numbers `j` and higher. -/
private theorem evict_loop (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e)
    (waiting : T.waiting ≠ 0#64) (enough : n + ys.length * c ≤ undoRoom c most)
    (next : ∀ q heap w, UndoRegs K w cell r e s g q → q 24 = (undoVector r).1 →
      RefVector p (undoVector r).1 cs ys heap →
        UndoState p lib H C K T cell r m i V R ts us { f with spare := ys } V
          (front r ++ (((undoVector r) :: cs) ++ back r)) (n + ys.length * c) heap →
            Leads p lib ⟨coreRV64DisconnectTipBase + 1082#64, q, heap⟩ post)
    (k j : Nat) (count : j + (k + 1) = ys.length) (u : Nat → Word) (mid : Memory)
    (state : UndoState p lib H C K T cell r m i V R ts us { f with spare := ys } V
      (front r ++ (((undoVector r) :: cs) ++ back r)) (n + j * c) mid)
    (vector : RefVector p (undoVector r).1 cs ys mid)
    (regs : UndoRegs K w cell r e s g u) (u24 : u 24 = (undoVector r).1)
    (u9 : u 9 = readLE mid (undoVector r).1 8 + BitVec.ofNat 64 (16 * j))
    (last : w = readLE mid (undoVector r).1 8 + BitVec.ofNat 64 (16 * ys.length)) :
    Leads p lib ⟨coreRV64DisconnectTipBase + 1064#64, u, mid⟩ post := by
  obtain ⟨x, at_⟩ : ∃ x, ys[j]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨shown, value, _⟩ := vector.items j x at_
  have room : (j + 1) * c ≤ ys.length * c := Nat.mul_le_mul_right c (by omega)
  have count' : n + j * c + c = n + (j + 1) * c := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  refine evict_one entry waiting (by omega) (List.mem_of_getElem? at_) state regs u9 shown value
    fun q heap regs more state settled => ?_
  have vector' := vector.settled settled fun q mem =>
    List.mem_append_right _ (List.mem_append_left _ mem)
  have base : readLE heap (undoVector r).1 8 = readLE mid (undoVector r).1 8 :=
    read_copied (copy_head (settled.copies (undoVector r) (by simp)) (show 8 ≤ 24 by decide))
  rw [count'] at state
  rw [← base] at u9 last
  obtain ⟨m9, m24, m25, m26⟩ := more
  have step : readLE heap (undoVector r).1 8 + BitVec.ofNat 64 (16 * j) + 16#64 =
      readLE heap (undoVector r).1 8 + BitVec.ofNat 64 (16 * (j + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  have nine : q 9 + 16#64 = readLE heap (undoVector r).1 8 + BitVec.ofNat 64 (16 * (j + 1)) := by
    rw [m9, u9, step]
  clear step m9 u9 m25 m26 value at_ settled base
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  rv_run code' 1064
  rw [nine]
  cases k with
  | zero =>
    rw [ite_eq_left (by rw [last, show j + 1 = ys.length by omega])]
    rw [show j + 1 = ys.length by omega] at state
    exact next _ heap w (by undo_regs) (by rv_fact) vector' state
  | succ k =>
    have small := vector.small
    rw [ite_eq_right fun same => by
      rw [last, BitVec.add_right_inj] at same
      have := congrArg BitVec.toNat same
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega]
    exact evict_loop entry waiting enough next k (j + 1) (by omega) _ heap state vector'
      (by undo_regs) (by rv_fact) (by rv_fact) last
termination_by k

set_option maxRecDepth 65536 in
/-- If the program has a pool of waiting transactions, it moves the transactions of the block into
the pool for disconnected blocks. -/
theorem leads_undoPool (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T cell r m i V R ts us f V (undoBack r) n mid)
    (regs : UndoRegs K T.pool cell r e s g u) (enough : n + c + most * c + c ≤ undoRoom c most)
    (held : f.held = undoHeld e s 1) (spare : f.spare = [])
    (next : ∀ q heap w k, UndoRegs K w cell r e s g q → k ≤ n + c + most * c + c →
      UndoState p lib H C K T cell r m i V R ts us f V (undoBack r) k heap →
        Leads p lib ⟨coreRV64DisconnectTipBase + 1092#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64DisconnectTipBase + 1030#64, u, mid⟩ post := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  obtain ⟨⟨_, _, _, run⟩, _⟩ := id state
  have ⟨waitShown, wait⟩ := entry.calls.waits run.run.node
  have vectorOwned : Owned p.readable p.writable 8 (undoVector r) := by region
  rv_run code' 1034
  by_cases pool : T.pool = 0#64
  · rw [ite_eq_left pool]
    exact next _ mid T.pool n (by undo_regs) (by omega) state
  rw [ite_eq_right pool]
  rv_run code' 1040
  by_cases waiting : T.waiting = 0#64
  · rw [ite_eq_left waiting]
    exact next _ mid T.pool n (by undo_regs) (by omega) state
  rw [ite_eq_right waiting]
  rv_run code'
  refine leads_undoCall (s := s) (g := g) (w := T.pool)
    (ret := coreRV64DisconnectTipBase + 1056#64) entry (as := front r) (X := [undoVector r])
      (bs := back r) state (by undo_regs) (by rv_fact; rfl) (by decide) (by omega)
        (fun _ _ _ ready => entry.calls.recycles ready held spare entry.stage vectorOwned
          (by rv_fact) (by rv_fact) (by rv_fact))
          (fun _ _ _ _ ⟨_, _, _, _, same, vector⟩ => same ▸ vector.apart)
            fun f' q E heap regs more state ⟨ys, cs, short, phase, same, vector⟩ _ => ?_
  subst phase same
  have bound : ys.length * c ≤ most * c := Nat.mul_le_mul_right c short
  suffices done : ∀ q heap w, UndoRegs K w cell r e s g q → q 24 = (undoVector r).1 →
      RefVector p (undoVector r).1 cs ys heap →
        UndoState p lib H C K T cell r m i V R ts us { f with spare := ys } V
          (front r ++ ((undoVector r :: cs) ++ back r)) (n + c + ys.length * c) heap →
            Leads p lib ⟨coreRV64DisconnectTipBase + 1082#64, q, heap⟩ post by
    obtain ⟨m9, m24, m25, m26⟩ := more
    have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
    have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
    have code' := (entry.act.frozen later) .disconnectTip
    have last := vector.last
    rv_run code' 1064
    by_cases none : ys.length = 0
    · rw [ite_eq_left (by rw [none]; exact BitVec.add_zero _)]
      refine done _ heap (readLE heap (undoVector r).1 8 + BitVec.ofNat 64 (16 * ys.length))
        (by undo_regs) (by rv_fact) vector ?_
      rwa [none, Nat.zero_mul]
    · have small := vector.small
      rw [ite_eq_right fun same => by
        have := congrArg BitVec.toNat 
          ((BitVec.add_right_inj _).mp (same.trans (BitVec.add_zero _).symm))
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        omega]
      exact evict_loop entry waiting (by omega) done (ys.length - 1) 0 (by omega) _ heap
        (by rwa [Nat.zero_mul]) vector (by undo_regs) (by rv_fact)
          (by rw [Nat.mul_zero, BitVec.add_zero]; rv_fact) rfl
  intro q heap w regs u24 vector state
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  rv_run code'
  refine leads_undoCall (s := s) (g := g) (w := w)
    (ret := coreRV64DisconnectTipBase + 1092#64) entry (as := front r) (X := undoVector r :: cs)
      (bs := back r) state (by undo_regs) (by rv_fact; rfl) (by decide) (by omega)
        (fun _ _ _ ready => entry.calls.frees ready vector (by rv_fact))
          (fun _ _ _ _ ⟨_, same, _⟩ => same ▸ List.pairwise_singleton _ _)
            fun f' q E heap regs _ state ⟨phase, same, _⟩ _ => ?_
  subst phase same
  have same : { f with spare := [] } = f := by rw [← spare]
  exact next q heap w _ regs (Nat.add_le_add_right (Nat.add_le_add_left bound _) c) (same ▸ state)

end BtcLean.Impl.ISA.RV64.Chain
