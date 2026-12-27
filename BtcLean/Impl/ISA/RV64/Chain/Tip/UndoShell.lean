import BtcLean.Impl.ISA.RV64.Chain.Tip.ShellRun
import BtcLean.Impl.ISA.RV64.Chain.Tip.UndoMerge

/-!
  # The memory of the coin view in Core's `DisconnectTip` on RV64

  Checked claims:
  * `leads_undoShell`: the program returns the chunks of the memory pool of the view, and then the
    nodes of the list of chunks.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H} {W : NodeRest H}
  {K : ChainPlace} {T : TipPlace} {cell d e s a b : Word} {c most n : Nat}
  {m0 m mid heap : Memory} {r u : Nat → Word} {i : Stage} {V V' : ChainView}
  {R R' ts us rs bs : List (Word × Nat)} {xs ys : List Word} {cs ds : List (Word × (Word × Nat))}
  {f : TipPhase} {post : State → Prop}

private theorem view_head (a : Word) : a + 18446744073709551104#64 = a - 576#64 + 64#64 := by
  bv_decide

set_option maxRecDepth 65536 in
/-- The loop that returns the chunks. -/
private theorem shell_chunks (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e)
    (h : ChunkRun p lib H W K cell r m (undoDeep r) rs i V' R' [] bs n (undoView r).1 ds cs a b mid)
    (some : cs ≠ []) (regs : UndoRegs K T.pool cell r e s T.verdict u) (u9 : u 9 = b)
    (u24 : u 24 = r 2 - 512#64)
    (next : ∀ q heap, UndoRegs K T.pool cell r e s T.verdict q → q 24 = r 2 - 512#64 →
      ChunkRun p lib H W K cell r m (undoDeep r) rs i V' R' [] bs n (undoView r).1 (ds ++ cs) [] a
        (r 2 - 512#64) heap → RangesKept H bs mid heap →
          Leads p lib ⟨coreRV64DisconnectTipBase + 820#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64DisconnectTipBase + 802#64, u, mid⟩ post := by
  induction cs generalizing ds b u mid with
  | nil => exact absurd rfl some
  | cons x cs loop =>
    have ⟨run, start, whole, rest, chunks⟩ := h
    obtain ⟨rfl, _, _, node, _, chunk, tail⟩ := rest
    obtain ⟨live, _, _⟩ := chunks x (.head _)
    have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
    have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
    have ⟨host, _⟩ := run.saved
    have later := entry.ready.later.trans run.run.later
    have code' := (entry.act.frozen later) .disconnectTip
    have keep := host.keep
    rv_run code'
    rv_heap (leads_deleteAligned (n := x.2.2) entry.aligned) with q heap same kept' release
    have low : ∀ q ∈ [(r 2 - 912#64 - 4096#64, 4096)], Part q (undoDeep r) :=
      List.forall_mem_singleton.mpr (by region)
    have link := h.link release low
    have still := h.still release low
    have h := h.next release same low
    have ⟨host, _⟩ := h.run.saved
    have later := entry.ready.later.trans h.run.run.later
    have code' := (entry.act.frozen later) .disconnectTip
    rv_run code' 820
    have last (none : cs = []) : readLE mid x.1 8 = r 2 - 576#64 + 64#64 := by
      subst none
      exact tail
    refine leads_branch (fun done => ?_) fun back => ?_
    · have none : cs = [] := by
        cases cs with
        | nil => rfl
        | cons y cs => exact absurd (tail.1.symm.trans (done.trans (view_head _))) tail.2.1
      subst none
      refine next _ heap (by undo_regs) (by rv_fact) ?_ ?_
      have done : readLE mid x.1 8 = r 2 - 512#64 := done.trans (sub_literal _ rfl).symm
      · exact done ▸ h
      · exact still
    · have more : cs ≠ [] := fun none => back ((last none).trans (view_head _).symm)
      exact loop h more (by undo_regs) (by rv_fact) (by rv_fact) fun q heap regs q24 h more =>
        next q heap regs q24 (by simpa using h) (still.trans more)

set_option maxRecDepth 65536 in
/-- The loop that returns the nodes of the list. -/
private theorem shell_nodes (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e)
    (h : NodeListRun p lib H W K cell r m (undoDeep r) rs i V' R' [] bs n (undoView r).1 cs b mid)
    (some : cs ≠ []) (regs : UndoRegs K T.pool cell r e s T.verdict u) (u9 : u 9 = b)
    (u24 : u 24 = r 2 - 512#64)
    (next : ∀ q heap, UndoRegs K T.pool cell r e s T.verdict q →
      TipRun p lib H W K cell r m (undoDeep r) rs i V' R' (undoView r :: bs) n heap →
        RangesKept H bs mid heap →
          Leads p lib ⟨coreRV64DisconnectTipBase + 844#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64DisconnectTipBase + 826#64, u, mid⟩ post := by
  induction cs generalizing b u mid with
  | nil => exact absurd rfl some
  | cons x cs loop =>
    have ⟨run, rest⟩ := h
    obtain ⟨rfl, _, _, node, live, _, tail⟩ := rest
    have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
    have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
    have ⟨host, _⟩ := run.saved
    have later := entry.ready.later.trans run.run.later
    have code' := (entry.act.frozen later) .disconnectTip
    have keep := host.keep
    rv_run code'
    rv_heap (leads_delete (n := 24) entry.cover.heaps) with q heap same kept' release
    have low : ∀ q ∈ [(r 2 - 912#64 - 4096#64, 4096)], Part q (undoDeep r) :=
      List.forall_mem_singleton.mpr (by region)
    have still := h.still release low
    have h := h.next release same low
    have ⟨host, _⟩ := h.run.saved
    have later := entry.ready.later.trans h.run.run.later
    have code' := (entry.act.frozen later) .disconnectTip
    rv_run code' 844
    have last (none : cs = []) : readLE mid x.1 8 = r 2 - 576#64 + 64#64 := by
      subst none
      exact tail
    refine leads_branch (fun done => ?_) fun back => ?_
    · have none : cs = [] := by
        cases cs with
        | nil => rfl
        | cons y cs => exact absurd (tail.1.symm.trans (done.trans (view_head _))) tail.2.1
      subst none
      exact next _ heap (by undo_regs) h.run still
    · have more : cs ≠ [] := fun none => back ((last none).trans (view_head _).symm)
      exact loop h more (by undo_regs) (by rv_fact) (by rv_fact) fun q heap regs run rest =>
        next q heap regs run (still.trans rest)

private theorem ring_back (a : Word) : a - 576#64 + 296#64 = a - 280#64 := by bv_decide
private theorem ring_next (a : Word) : a - 576#64 + 304#64 = a - 272#64 := by bv_decide
private theorem ring_mark (a : Word) : a - 576#64 + 256#64 = a - 320#64 := by bv_decide
private theorem ring_script (a : Word) : a - 576#64 + 356#64 = a - 220#64 := by bv_decide
private theorem ring_list (a : Word) : a - 576#64 + 64#64 = a - 512#64 := by bv_decide

/-- The fields of the view in the frame. -/
private theorem shell_fields (h : ViewShell p H (undoView r).1 cs m) :
    readLE m (r 2 - 280#64) 8 = r 2 - 320#64 ∧ readLE m (r 2 - 272#64) 8 = r 2 - 320#64 ∧
      readLE m (r 2 - 220#64) 4 = 0#64 := by
  have back : readLE m (r 2 - 576#64 + 296#64) 8 = r 2 - 576#64 + 256#64 := h.back
  have fore : readLE m (r 2 - 576#64 + 304#64) 8 = r 2 - 576#64 + 256#64 := h.next
  have script : readLE m (r 2 - 576#64 + 356#64) 4 = 0#64 := h.script
  rw [ring_back, ring_mark] at back
  rw [ring_next, ring_mark] at fore
  rw [ring_script] at script
  exact ⟨back, fore, script⟩

set_option maxRecDepth 65536 in
/-- The program returns the memory of the view. -/
private theorem shell_memory (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T cell r m i V R ts us f V
      ((undoView r :: chunkParts cs) ++ bs) n mid)
    (regs : UndoRegs K T.pool cell r e s T.verdict u) (shell : ViewShell p H (undoView r).1 cs mid)
    (next : ∀ q heap, UndoRegs K T.pool cell r e s T.verdict q →
      UndoState p lib H C K T cell r m i V R ts us f V (undoView r :: bs) n heap →
        Leads p lib ⟨coreRV64DisconnectTipBase + 844#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64DisconnectTipBase + 782#64, u, mid⟩ post := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  have ⟨_, _, script⟩ := shell_fields shell
  obtain ⟨⟨V', R', calm, run⟩, reason⟩ := state
  have form : ((undoView r :: chunkParts cs) ++ bs) ++ verdictParts T.verdict us =
      [] ++ ((((undoView r).1, 456) :: chunkParts cs) ++ (bs ++ verdictParts T.verdict us)) := by
    simp
  rw [form] at run
  have h := shell.chunkRun run
  have own (heap : Memory) (settled : RangesKept H (bs ++ verdictParts T.verdict us) mid heap) :=
    reason.settled (settled.mono fun q mem => List.mem_append_right _ mem)
  obtain ⟨a, start⟩ : ∃ a, readLE mid (r 2 - 576#64 + 64#64) 8 = a := ⟨_, rfl⟩
  have walk : ChunkWalk p H mid (r 2 - 576#64 + 64#64) a cs := start ▸ shell.walk
  have first := start
  rw [ring_list] at start
  rv_run code'
  rv_run code' 802 844
  refine leads_branch (fun done => ?_) fun more => ?_
  · have none : cs = [] := by
      cases cs with
      | nil => rfl
      | cons x cs => exact absurd (walk.1.symm.trans (done.trans (view_head _))) walk.2.1
    subst none
    exact next _ mid (by undo_regs) ⟨⟨V', R', calm, h.nodes.run⟩, reason⟩
  have some : cs ≠ [] := by
    rintro rfl
    exact more (walk.trans ((ring_list _).trans (sub_literal _ rfl)))
  refine shell_chunks (s := s) entry h some (by undo_regs) (by rv_fact)
    (by rv_fact) fun q heap regs q24 h still => ?_
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨host, _⟩ := h.run.saved
  have later := entry.ready.later.trans h.run.run.later
  have code' := (entry.act.frozen later) .disconnectTip
  have start : readLE heap (r 2 - 576#64 + 64#64) 8 = a := h.start.trans first
  rw [ring_list] at start
  rv_run code' 826
  rw [ite_eq_right more]
  exact shell_nodes entry h.nodes some (by undo_regs) (by rv_fact) (by rv_fact)
    fun q heap regs run rest => next q heap regs ⟨⟨V', R', calm, run⟩, own _ (still.trans rest)⟩

set_option maxRecDepth 65536 in
/-- The program removes the view from the ring of changed coins and returns its memory. -/
theorem leads_undoShell (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T cell r m i V R ts us f V
      ((undoView r :: chunkParts cs) ++ bs) n mid)
    (regs : UndoRegs K T.pool cell r e s T.verdict u) (shell : ViewShell p H (undoView r).1 cs mid)
    (next : ∀ q heap, UndoRegs K T.pool cell r e s T.verdict q →
      UndoState p lib H C K T cell r m i V R ts us f V (undoView r :: bs) n heap →
        Leads p lib ⟨coreRV64DisconnectTipBase + 844#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64DisconnectTipBase + 760#64, u, mid⟩ post := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨u2, u8, u18, u19, u20, u21, u22, u23, kept⟩ := regs
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  have ⟨back, fore, _⟩ := shell_fields shell
  rv_run code' 782
  refine leads_branch (fun _ => ?_) fun _ => ?_
  · exact shell_memory entry state (by undo_regs) shell next
  · rv_run code' 782
    rw [store_same (m := mid) (by rv_fact), store_same (by rv_fact)]
    exact shell_memory entry state (by undo_regs) shell next

end BtcLean.Impl.ISA.RV64.Chain
