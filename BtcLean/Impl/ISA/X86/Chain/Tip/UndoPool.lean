import BtcLean.Impl.ISA.X86.Chain.Tip.UndoRead

/-!
  # `DisconnectTip` on x86-64 and the transaction pool

  Checked claims:
  * `leads_undoPool`: the program moves the transactions of the block into the pool for
    disconnected blocks, and it removes the returned transactions from the pool of waiting ones.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady TipHost UndoCalls UndoEntry TipRun
  TipState TipReady TipTurns TipDoes
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {K : ChainPlace} {T : TipPlace} {fs d e s v w z a x : Word} {c most n j k : Nat}
  {m0 m mid heap : Memory} {r u q : Nat → Word} {g : Flags} {i : Stage} {V : ChainView}
  {R ts us own bs cs D : List (Word × Nat)} {xs ys : List Word} {f : TipPhase}
  {post : State → Prop}

/-- A vector survives if its ranges keep their bytes. -/
private theorem vector_settled (h : RefVector (user p) a bs xs m) (same : RangesKept H D m heap)
    (inside : ∀ q ∈ (a, 24) :: bs, q ∈ D) : RefVector (user p) a bs xs heap := by
  have copy : Copy m heap a a 24 := same.copies _ (inside _ (.head _))
  have first : readLE heap a 8 = readLE m a 8 := by x_fact
  have last : readLE heap (a + 8#64) 8 = readLE m (a + 8#64) 8 := by x_fact
  refine ⟨h.object, by rw [last, first, h.last], h.small, fun j x at_ => ?_, h.apart⟩
  obtain ⟨shown, value, b, mem, part⟩ := h.items j x at_
  rw [first]
  exact ⟨shown, (read_copied (copy_part (same.copies b (inside b (.tail _ mem))) part)).trans
    value, b, mem, part⟩

/-- The other parts of the frame. -/
private abbrev poolFront (r : Nat → Word) : List (Word × Nat) := [undoLow r, undoPair r]

private abbrev poolBack (r : Nat → Word) : List (Word × Nat) :=
  [undoBest r, undoHash r, undoView r, (r 4 - 656#64, 8), (r 4 - 584#64, 64),
    (r 4 - 1048568#64, 3328)]

set_option maxRecDepth 65536 in
/-- The program removes one transaction. -/
private theorem evict_one (entry : UndoEntry p lib H C K T fs c most m0 r m i V R ts xs d e)
    (waiting : T.waiting ≠ 0#64) (enough : n + c ≤ undoRoom c most) (mem : x ∈ f.spare)
    (state : UndoState p lib H C K T fs r m i V R ts us f V own n mid)
    (low : undoLow r ∈ own) (kept : UndoKept K r e s v w u mid) (u4 : u 4 = r 4 - 760#64)
    (u13 : u 13 = z) (shown : Shown (reads p) 8 (z, 8)) (value : readLE mid z 8 = x)
    (next : ∀ q g heap, q 4 = r 4 - 760#64 → UndoKept K r e s v w q heap → UndoMore q u →
      UndoState p lib H C K T fs r m i V R ts us f V own (n + c) heap → RangesKept H own mid heap →
        Leads p lib ⟨coreAMD64DisconnectTipBase + 1153#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectTipBase + 1128#64, u, g, mid, fs⟩ post := by
  have stack : Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) := by
    have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
    have all := entry.ready.stack
    rwa [base] at all
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  have ⟨⟨_, _, _, run⟩, _⟩ := id state
  have ⟨waitShown, wait⟩ := entry.calls.waits run.run.node
  have one := kept.state
  have frame := kept.frame
  x_run code'
  refine leads_undoPush entry state kept ?_ rfl fun pushed state kept back first => ?_
  · simp only [Keeps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
  exact leads_undoBare entry state kept low (by x_fact) back (by unfold Canonical; decide) enough
    (fun _ _ _ ready => entry.calls.evicts ready mem waiting (by x_fact) (by x_fact) (by x_fact))
    fun q g heap q4 kept more state _ settled =>
      next q g heap q4 kept ⟨more.1.trans (by x_fact), more.2.trans (by x_fact)⟩ state
        (first.trans settled)

set_option maxRecDepth 65536 in
/-- The program removes the transactions with the numbers `j` and higher. -/
private theorem evict_loop (entry : UndoEntry p lib H C K T fs c most m0 r m i V R ts xs d e)
    (waiting : T.waiting ≠ 0#64) (enough : n + ys.length * c ≤ undoRoom c most)
    (next : ∀ q g heap z, q 4 = r 4 - 760#64 → UndoKept K r e s z (undoVector r).1 q heap →
      q 14 = v → RefVector (user p) (undoVector r).1 cs ys heap →
        UndoState p lib H C K T fs r m i V R ts us { f with spare := ys } V
          (poolFront r ++ (((undoVector r) :: cs) ++ poolBack r)) (n + ys.length * c) heap →
            Leads p lib ⟨coreAMD64DisconnectTipBase + 1162#64, q, g, heap, fs⟩ post)
    (k j : Nat) (count : j + (k + 1) = ys.length) (u : Nat → Word) (g : Flags) (mid : Memory)
    (state : UndoState p lib H C K T fs r m i V R ts us { f with spare := ys } V
      (poolFront r ++ (((undoVector r) :: cs) ++ poolBack r)) (n + j * c) mid)
    (vector : RefVector (user p) (undoVector r).1 cs ys mid)
    (kept : UndoKept K r e s z (undoVector r).1 u mid) (u4 : u 4 = r 4 - 760#64)
    (u14 : u 14 = v)
    (u13 : u 13 = readLE mid (undoVector r).1 8 + BitVec.ofNat 64 (16 * j))
    (last : z = readLE mid (undoVector r).1 8 + BitVec.ofNat 64 (16 * ys.length)) :
    Leads p lib ⟨coreAMD64DisconnectTipBase + 1128#64, u, g, mid, fs⟩ post := by
  obtain ⟨x, at_⟩ : ∃ x, ys[j]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨shown, value, _⟩ := vector.items j x at_
  have room : (j + 1) * c ≤ ys.length * c := Nat.mul_le_mul_right c (by omega)
  have count' : n + j * c + c = n + (j + 1) * c := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  refine evict_one entry waiting (by omega) (List.mem_of_getElem? at_) state (by simp) kept u4
    u13 shown value fun q g heap q4 kept more state settled => ?_
  have vector' := vector_settled vector settled fun q mem =>
    List.mem_append_right _ (List.mem_append_left _ mem)
  have base : readLE heap (undoVector r).1 8 = readLE mid (undoVector r).1 8 :=
    read_copied (copy_head (settled.copies (undoVector r) (by simp)) (show 8 ≤ 24 by decide))
  rw [count'] at state
  rw [← base] at u13 last
  have step : readLE heap (undoVector r).1 8 + BitVec.ofNat 64 (16 * j) + 16#64 =
      readLE heap (undoVector r).1 8 + BitVec.ofNat 64 (16 * (j + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  have next13 : q 13 + 16#64 =
      readLE heap (undoVector r).1 8 + BitVec.ofNat 64 (16 * (j + 1)) := by
    rw [more.1, u13, step]
  have q14 : q 14 = v := more.2.trans u14
  have q15 := kept.other
  clear step u13 value at_ settled base
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  x_run code' 1128 1162
  rw [next13]
  cases k with
  | zero =>
    rw [ite_eq_left (by rw [last, show j + 1 = ys.length by omega])]
    rw [show j + 1 = ys.length by omega] at state
    exact next _ _ heap z (by x_fact) (kept.moved (by x_keeps)) (by x_fact) vector' state
  | succ k =>
    have small := vector.small
    rw [ite_eq_right fun same => by
      rw [last, BitVec.add_right_inj] at same
      have := congrArg BitVec.toNat same
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega]
    exact evict_loop entry waiting enough next k (j + 1) (by omega) _ _ heap state vector'
      (kept.moved (by x_keeps)) (by x_fact) (by x_fact) (by x_fact) last
termination_by k

private theorem undo_end (x : Word) : x - 680#64 + 8#64 = x - 672#64 := by bv_decide

private theorem undo_back (x y : Word) : x + y - x = y := by bv_decide

private theorem undo_at_begin (x : Word) : x + 18446744073709550936#64 = x - 680#64 := by
  bv_decide

set_option maxRecDepth 65536 in
/-- If the program has a pool of waiting transactions, it moves the transactions of the block into
the pool for disconnected blocks. -/
theorem leads_undoPool (entry : UndoEntry p lib H C K T fs c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T fs r m i V R ts us f V (undoParts r) n mid)
    (kept : UndoKept K r e s T.pool T.verdict u mid) (u4 : u 4 = r 4 - 760#64)
    (u13 : u 13 = K.state) (enough : n + c + most * c + c ≤ undoRoom c most)
    (held : f.held = undoHeld e s 1) (spare : f.spare = [])
    (next : ∀ q g heap z w k, q 4 = r 4 - 760#64 → q 14 = u 14 → UndoKept K r e s z w q heap →
      k ≤ n + c + most * c + c →
      UndoState p lib H C K T fs r m i V R ts us f V (undoParts r) k heap →
        Leads p lib ⟨coreAMD64DisconnectTipBase + 1174#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectTipBase + 1064#64, u, g, mid, fs⟩ post := by
  have stack : Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) := by
    have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
    have all := entry.ready.stack
    rwa [base] at all
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  have ⟨⟨_, _, _, run⟩, _⟩ := id state
  have ⟨waitShown, wait⟩ := entry.calls.waits run.run.node
  have frame := kept.frame
  have pool := kept.other
  have block : u 3 = s := kept.block
  have skip : n ≤ n + c + most * c + c := by omega
  x_run code'
  by_cases noPool : T.pool = 0#64
  · rw [ite_eq_left noPool]
    exact next _ _ mid T.pool T.verdict n (by x_fact) (by x_fact) (kept.moved (by x_keeps)) skip
      state
  rw [ite_eq_right noPool]
  x_run code'
  by_cases noWait : T.waiting = 0#64
  · rw [ite_eq_left noWait]
    exact next _ _ mid T.pool T.verdict n (by x_fact) (by x_fact) (kept.moved (by x_keeps)) skip
      state
  rw [ite_eq_right noWait]
  x_run code' 1100
  refine leads_pause (known := fun fin => Changes [(r 4 - 736#64, 8)] mid fin ∧
    readLE fin (r 4 - 736#64) 8 = (undoVector r).1)
    ⟨by region, by x_fact⟩ fun fin ⟨step, slot⟩ => ?_
  have state := UndoState.stored (as := undoParts r) (bs := [])
    (show UndoState p lib H C K T fs r m i V R ts us f V (undoParts r ++ []) n mid by
      rw [List.append_nil]; exact state) step
    (List.forall_mem_singleton.mpr
      ⟨show RV64.Span (writes p) (r 4 - 736#64) 8 by region, undoLow r, by simp, by region⟩)
  rw [List.append_nil] at state
  replace kept : UndoKept K r e s T.pool (undoVector r).1 u fin := by
    have slots : Copy mid fin (r 4 - 728#64) (r 4 - 728#64) 16 := changes_copy step
      (List.forall_mem_singleton.mpr
        (show Apart (r 4 - 736#64, 8) (r 4 - 728#64, 16) by region))
    exact ⟨kept.frame, kept.tip, kept.block, kept.other, kept.forward,
      (by have := kept.state; x_fact), (by have := kept.body; x_fact), slot⟩
  clear step slot
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  have frame := kept.frame
  x_run code'
  refine leads_undoPush entry state kept ?_ rfl fun heap state kept back _ => ?_
  · simp only [Keeps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
  refine leads_undoCall entry (as := poolFront r) (X := [undoVector r]) (bs := poolBack r)
    state kept (by simp) (by x_fact) back (by unfold Canonical; decide) (by omega)
    (fun _ _ _ ready => entry.calls.recycles (a := (undoVector r).1) ready held spare entry.stage
      (show Owned (reads p) (writes p) 8 (r 4 - 680#64, 24) by region) (by x_fact) (by x_fact)
      (by x_fact))
    (fun _ _ _ _ ⟨_, _, _, _, same, vector⟩ => same ▸ vector.apart)
    fun f' q g E heap q4 kept more state ⟨ys, cs, short, phase, same, vector⟩ _ => ?_
  subst phase same
  have q14 : q 14 = u 14 := more.2.trans (by x_fact)
  have total : n + c + ys.length * c + c ≤ n + c + most * c + c := by
    have := Nat.mul_le_mul_right c short
    omega
  have free : ∀ (u' : Nat → Word) (g' : Flags) (fin : Memory) (z : Word),
      u' 4 = r 4 - 760#64 → u' 14 = u 14 → UndoKept K r e s z (undoVector r).1 u' fin →
      RefVector (user p) (undoVector r).1 cs ys fin →
      UndoState p lib H C K T fs r m i V R ts us { f with spare := ys } V
        (poolFront r ++ (((undoVector r) :: cs) ++ poolBack r)) (n + c + ys.length * c) fin →
        Leads p lib ⟨coreAMD64DisconnectTipBase + 1162#64, u', g', fin, fs⟩ post := by
    intro u' g' fin z u4 u14 kept vector state
    have ⟨_, later⟩ := state.base entry.ready.later
    have code' := (entry.act.frozen later) .disconnectTip
    have frame := kept.frame
    have slot := kept.slot
    x_run code'
    refine leads_undoPush entry state kept ?_ rfl fun heap state kept back first => ?_
    · simp only [Keeps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true]
      exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
    have vector := vector_settled vector first fun q mem =>
      List.mem_append_right _ (List.mem_append_left _ mem)
    refine leads_undoCall entry (as := poolFront r) (X := (undoVector r) :: cs) (bs := poolBack r)
      state kept (by simp) (by x_fact) back (by unfold Canonical; decide) (by omega)
      (fun _ _ _ ready => entry.calls.frees (a := (undoVector r).1) (bs := cs) ready vector
        (by x_fact))
      (fun _ _ _ _ h => h.2.1 ▸ List.pairwise_singleton _ _)
      fun f' q g E heap q4 kept more state ⟨phase, same, _⟩ _ => ?_
    subst phase same
    have ⟨_, later⟩ := state.base entry.ready.later
    have code' := (entry.act.frozen later) .disconnectTip
    have eq : ({ { f with spare := ys } with spare := [] } : TipPhase) = f := by
      cases f
      simp_all
    rw [eq] at state
    exact next q g heap z (undoVector r).1 (n + c + ys.length * c + c) q4
      (more.2.trans (by x_fact)) kept total state
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  have frame := kept.frame
  have last : readLE heap (r 4 - 672#64) 8 =
      readLE heap (r 4 - 680#64) 8 + BitVec.ofNat 64 (16 * ys.length) := by
    have at_ : (undoVector r).1 + 8#64 = r 4 - 672#64 := undo_end (r 4)
    have := vector.last
    rwa [at_] at this
  x_run code'
  rw [show r 4 + 18446744073709550936#64 = r 4 - 680#64 from undo_at_begin (r 4)]
  obtain ⟨B, hB⟩ : ∃ B, B = readLE heap (r 4 - 680#64) 8 := ⟨_, rfl⟩
  rw [← hB]
  have regs : ∀ i ∈ [3, 5, 12, 48],
      (put (put q 15 (B + BitVec.ofNat 64 (16 * ys.length))) 13 B) i = q i := by
    simp [put]
  have moved : UndoKept K r e s (B + BitVec.ofNat 64 (16 * ys.length)) (undoVector r).1
      (put (put q 15 (B + BitVec.ofNat 64 (16 * ys.length))) 13 B) heap :=
    ⟨(regs 5 (by simp)).trans kept.frame, (regs 12 (by simp)).trans kept.tip,
      (regs 3 (by simp)).trans kept.block, by simp [put],
      by simpa [Forward, regs 48 (by simp)] using kept.forward, kept.state, kept.body, kept.slot⟩
  have at4 : (put (put q 15 (B + BitVec.ofNat 64 (16 * ys.length))) 13 B) 4 = r 4 - 760#64 := by
    simpa [put] using q4
  have at14 : (put (put q 15 (B + BitVec.ofNat 64 (16 * ys.length))) 13 B) 14 = u 14 := by
    simpa [put] using q14
  cases empty : ys.length with
  | zero =>
    have same : B + BitVec.ofNat 64 (16 * 0) = B := BitVec.add_zero _
    rw [ite_eq_left same]
    rw [empty] at moved at4 at14
    refine free _ _ heap _ at4 at14 moved vector ?_
    rw [empty, Nat.zero_mul, Nat.add_zero]
    exact state
  | succ k =>
    have small := vector.small
    rw [ite_eq_right (show B + BitVec.ofNat 64 (16 * (k + 1)) ≠ B from fun same => by
      have := congrArg (fun t => t - B) same
      simp only [undo_back, BitVec.sub_self] at this
      have := congrArg BitVec.toNat this
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
      omega)]
    rw [empty] at moved at4 at14
    have ⟨_, later⟩ := state.base entry.ready.later
    have code' := (entry.act.frozen later) .disconnectTip
    x_run code' 1128
    refine evict_loop entry noWait (by have := Nat.mul_le_mul_right c short; omega)
      (fun q' g' heap' z q4' kept' q14' vector' state' =>
        free q' g' heap' z q4' q14' kept' vector' state')
      k 0 (by omega) _ _ heap (by rw [Nat.zero_mul, Nat.add_zero]; exact state) vector
      moved at4 at14 (by x_fact; rw [undo_at_begin]; exact hB)
      (by rw [empty]; exact congrArg (· + BitVec.ofNat 64 (16 * (k + 1))) hB)

end BtcLean.Impl.ISA.X86.Chain
