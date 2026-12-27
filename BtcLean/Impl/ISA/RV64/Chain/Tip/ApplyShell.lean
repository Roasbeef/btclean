import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyRegs
import BtcLean.Impl.ISA.RV64.Chain.Tip.ShellRun
import BtcLean.Impl.ISA.SameStore

/-!
  # The end of the coin view in Core's `ConnectTip` on RV64

  The program has this code twice: after a block that fits and after another block. The two copies
  differ in one register.

  Checked claims:
  * `leads_applyShell`: the program returns the memory of the coin view.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H} {W : NodeRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e a b mode code : Word} {c k z n o : Nat}
  {m0 m mid heap : Memory} {r u v q : Nat → Word} {i : Stage} {V V' Z : ChainView}
  {R R' ts us rs bs : List (Word × Nat)} {cs ds : List (Word × (Word × Nat))} {f : TipPhase}
  {start chunks rest nodes after : Word} {post : State → Prop}

/-- The two copies of the code. The register `o` has the address of a node of the list. The code
starts at `start`, the loops start at `chunks` and `nodes`, the first loop ends at `rest`, and the
program goes on at `after`. -/
def ShellSite (o : Nat) (start chunks rest nodes after : Word) : Prop :=
  o = 19 ∧ start = coreRV64ConnectTipBase + 1660#64 ∧ chunks = coreRV64ConnectTipBase + 1704#64 ∧
      rest = coreRV64ConnectTipBase + 1726#64 ∧ nodes = coreRV64ConnectTipBase + 1734#64 ∧
        after = coreRV64ConnectTipBase + 1754#64 ∨
    o = 8 ∧ start = coreRV64ConnectTipBase + 992#64 ∧
      chunks = coreRV64ConnectTipBase + 1036#64 ∧ rest = coreRV64ConnectTipBase + 1054#64 ∧
        nodes = coreRV64ConnectTipBase + 1062#64 ∧ after = coreRV64ConnectTipBase + 1080#64

/-- The registers that the code keeps. The first copy also keeps the address of the
`Chainstate`. -/
def ShellKept (o : Nat) (q u : Nat → Word) : Prop :=
  Keeps [2, 3, 4, 18, 20, 21, 22, 23, 24, 25, 26, 27] q u ∧ (o = 19 → q 8 = u 8)

/-- Two steps in a row. -/
theorem ShellKept.trans (h : ShellKept o v u) (k : ShellKept o q v) : ShellKept o q u :=
  ⟨fun j mem => (k.1 j mem).trans (h.1 j mem), fun same => (k.2 same).trans (h.2 same)⟩

/-- Prove `ShellKept` for the registers after some instructions. -/
local macro (name := shellKeptTactic) "shell_kept" : tactic => `(tactic| first
  | exact ⟨by rv_keeps, fun same => absurd same (by decide)⟩
  | exact ⟨by rv_keeps, fun _ => by rv_fact⟩)

private theorem view_head (a : Word) : a + 18446744073709551104#64 = a - 576#64 + 64#64 := by
  bv_decide

set_option maxRecDepth 65536 in
/-- The loop that returns the chunks. -/
private theorem shell_chunks
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (site : ShellSite o start chunks rest nodes after)
    (h : ChunkRun p lib H W K cell r m (applyDeep r) rs i V' R' [] bs n (applyView r).1 ds cs a b
      mid) (some : cs ≠ []) (u2 : u 2 = r 2 - 1760#64) (uo : u o = b) (u9 : u 9 = r 2 - 512#64)
    (next : ∀ q heap, ShellKept o q u → q 9 = r 2 - 512#64 →
      ChunkRun p lib H W K cell r m (applyDeep r) rs i V' R' [] bs n (applyView r).1 (ds ++ cs) []
        a (r 2 - 512#64) heap → RangesKept H bs mid heap →
          Leads p lib ⟨rest, q, heap⟩ post) :
    Leads p lib ⟨chunks, u, mid⟩ post := by
  induction cs generalizing ds b u mid with
  | nil => exact absurd rfl some
  | cons w cs loop =>
    have ⟨run, start, whole, others, chunks⟩ := h
    obtain ⟨rfl, _, _, node, _, chunk, tail⟩ := others
    obtain ⟨live, _, _⟩ := chunks w (.head _)
    have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
    have ⟨host, _⟩ := run.saved
    have later := entry.ready.later.trans run.run.later
    have code' := (entry.act.frozen later) .connectTip
    have keep := host.keep
    have last (none : cs = []) : readLE mid w.1 8 = r 2 - 576#64 + 64#64 := by
      subst none
      exact tail
    have low : ∀ q ∈ [(r 2 - 1760#64 - 4096#64, 4096)], Part q (applyDeep r) :=
      List.forall_mem_singleton.mpr (by region)
    rcases site with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    all_goals
      rv_run code'
      rv_heap (leads_deleteAligned (n := w.2.2) entry.aligned) with q heap same kept' release
      have link := h.link release low
      have still := h.still release low
      have h := h.next release same low
      have ⟨host, _⟩ := h.run.saved
      have later := entry.ready.later.trans h.run.run.later
      have code' := (entry.act.frozen later) .connectTip
      rv_run code' 1726 1054
      refine leads_branch (fun done => ?_) fun back => ?_
      · have none : cs = [] := by
          cases cs with
          | nil => rfl
          | cons y cs => exact absurd (tail.1.symm.trans (done.trans (view_head _))) tail.2.1
        subst none
        refine next _ heap (by shell_kept) (by rv_fact) ?_ ?_
        have done : readLE mid w.1 8 = r 2 - 512#64 := done.trans (sub_literal _ rfl).symm
        · exact done ▸ h
        · exact still
      · have more : cs ≠ [] := fun none => back ((last none).trans (view_head _).symm)
        refine loop h more (by rv_fact) (by rv_fact) (by rv_fact)
          fun q' heap' saves q9 h more => next q' heap' (ShellKept.trans ?_ saves) q9
            (by simpa using h) (still.trans more)
        shell_kept

set_option maxRecDepth 65536 in
/-- The loop that returns the nodes of the list. -/
private theorem shell_nodes
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (site : ShellSite o start chunks rest nodes after)
    (h : NodeListRun p lib H W K cell r m (applyDeep r) rs i V' R' [] bs n (applyView r).1 cs b mid)
    (some : cs ≠ []) (u2 : u 2 = r 2 - 1760#64) (uo : u o = b) (u9 : u 9 = r 2 - 512#64)
    (next : ∀ q heap, ShellKept o q u →
      TipRun p lib H W K cell r m (applyDeep r) rs i V' R' (applyView r :: bs) n heap →
        RangesKept H bs mid heap → Leads p lib ⟨after, q, heap⟩ post) :
    Leads p lib ⟨nodes, u, mid⟩ post := by
  induction cs generalizing b u mid with
  | nil => exact absurd rfl some
  | cons w cs loop =>
    have ⟨run, others⟩ := h
    obtain ⟨rfl, _, _, node, live, _, tail⟩ := others
    have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
    have ⟨host, _⟩ := run.saved
    have later := entry.ready.later.trans run.run.later
    have code' := (entry.act.frozen later) .connectTip
    have keep := host.keep
    have last (none : cs = []) : readLE mid w.1 8 = r 2 - 576#64 + 64#64 := by
      subst none
      exact tail
    have low : ∀ q ∈ [(r 2 - 1760#64 - 4096#64, 4096)], Part q (applyDeep r) :=
      List.forall_mem_singleton.mpr (by region)
    rcases site with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    all_goals
      rv_run code'
      rv_heap (leads_delete (n := 24) entry.cover.heaps) with q heap same kept' release
      have still := h.still release low
      have h := h.next release same low
      have ⟨host, _⟩ := h.run.saved
      have later := entry.ready.later.trans h.run.run.later
      have code' := (entry.act.frozen later) .connectTip
      rv_run code' 1754 1080
      refine leads_branch (fun done => ?_) fun back => ?_
      · have none : cs = [] := by
          cases cs with
          | nil => rfl
          | cons y cs => exact absurd (tail.1.symm.trans (done.trans (view_head _))) tail.2.1
        subst none
        exact next _ heap (by shell_kept) h.run still
      · have more : cs ≠ [] := fun none => back ((last none).trans (view_head _).symm)
        refine loop h more (by rv_fact) (by rv_fact) (by rv_fact)
          fun q' heap' saves run rest => next q' heap' (ShellKept.trans ?_ saves) run
            (still.trans rest)
        shell_kept

private theorem ring_back (a : Word) : a - 576#64 + 296#64 = a - 280#64 := by bv_decide
private theorem ring_next (a : Word) : a - 576#64 + 304#64 = a - 272#64 := by bv_decide
private theorem ring_mark (a : Word) : a - 576#64 + 256#64 = a - 320#64 := by bv_decide
private theorem ring_script (a : Word) : a - 576#64 + 356#64 = a - 220#64 := by bv_decide
private theorem ring_list (a : Word) : a - 576#64 + 64#64 = a - 512#64 := by bv_decide

/-- The fields of the view in the frame. -/
private theorem shell_fields (h : ViewShell p H (applyView r).1 cs m) :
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
private theorem shell_memory
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (site : ShellSite o start chunks rest nodes after)
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us f Z
      ((applyView r :: chunkParts cs) ++ bs) n mid)
    (u2 : u 2 = r 2 - 1760#64) (shell : ViewShell p H (applyView r).1 cs mid)
    (next : ∀ q heap, ShellKept o q u →
      ApplyState p lib H C K T cell r m V R ts i mode code us f Z (applyView r :: bs) n heap →
        Leads p lib ⟨after, q, heap⟩ post) :
    Leads p lib ⟨start + 22#64, u, mid⟩ post := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have ⟨_, _, script⟩ := shell_fields shell
  obtain ⟨⟨V', R', calm, run⟩, reason⟩ := state
  have form : ((applyView r :: chunkParts cs) ++ bs) ++ verdictParts T.verdict us =
      [] ++ ((((applyView r).1, 456) :: chunkParts cs) ++ (bs ++ verdictParts T.verdict us)) := by
    simp
  rw [form] at run
  have h := shell.chunkRun run
  have own (heap : Memory) (settled : RangesKept H (bs ++ verdictParts T.verdict us) mid heap) :=
    reason.settled (settled.mono fun q mem => List.mem_append_right _ mem)
  obtain ⟨a, start⟩ : ∃ a, readLE mid (r 2 - 576#64 + 64#64) 8 = a := ⟨_, rfl⟩
  have walk : ChunkWalk p H mid (r 2 - 576#64 + 64#64) a cs := start ▸ shell.walk
  have first := start
  rw [ring_list] at start
  have nothing (done : a = r 2 + 18446744073709551104#64) : cs = [] := by
    cases cs with
    | nil => rfl
    | cons x cs => exact absurd (walk.1.symm.trans (done.trans (view_head _))) walk.2.1
  have some (more : ¬a = r 2 + 18446744073709551104#64) : cs ≠ [] := by
    rintro rfl
    exact more (walk.trans ((ring_list _).trans (sub_literal _ rfl)))
  have site' := site
  rcases site with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    rv_run code' 1682 1014
    rv_run code' 1704 1754 1036 1080
    refine leads_branch (fun done => ?_) fun more => ?_
    · obtain rfl := nothing done
      exact next _ mid (by shell_kept) ⟨⟨V', R', calm, h.nodes.run⟩, reason⟩
    refine shell_chunks entry site' h (some more) (by rv_fact) (by rv_fact) (by rv_fact)
      fun q heap saves q9 h still => ?_
    have kept := saves.1
    have ⟨host, _⟩ := h.run.saved
    have later := entry.ready.later.trans h.run.run.later
    have code' := (entry.act.frozen later) .connectTip
    have start : readLE heap (r 2 - 576#64 + 64#64) 8 = a := h.start.trans first
    rw [ring_list] at start
    rv_run code' 1734 1062
    rw [ite_eq_right more]
    refine shell_nodes entry site' h.nodes (some more) (by rv_fact) (by rv_fact) (by rv_fact)
      fun q heap saves' run rest => next q heap (ShellKept.trans ?_ saves')
        ⟨⟨V', R', calm, run⟩, own _ (still.trans rest)⟩
    refine ShellKept.trans ?_ (ShellKept.trans saves ?_)
    all_goals shell_kept

set_option maxRecDepth 65536 in
/-- The program removes the view from the ring of changed coins and returns its memory. -/
theorem leads_applyShell
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (site : ShellSite o start chunks rest nodes after)
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us f Z
      ((applyView r :: chunkParts cs) ++ bs) n mid)
    (u2 : u 2 = r 2 - 1760#64) (shell : ViewShell p H (applyView r).1 cs mid)
    (next : ∀ q heap, ShellKept o q u →
      ApplyState p lib H C K T cell r m V R ts i mode code us f Z (applyView r :: bs) n heap →
        Leads p lib ⟨after, q, heap⟩ post) :
    Leads p lib ⟨start, u, mid⟩ post := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨⟨host, _⟩, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have ⟨back, fore, _⟩ := shell_fields shell
  have memory {q : Nat → Word} (saves : ShellKept o q u) :
      Leads p lib ⟨start + 22#64, q, mid⟩ post :=
    shell_memory entry site state ((saves.1 2 (by decide)).trans u2) shell fun q' heap kept =>
      next q' heap (saves.trans kept)
  rcases site with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    rv_run code' 1682 1014
    refine leads_branch (fun _ => ?_) fun _ => ?_
    · exact memory (by shell_kept)
    · rv_run code' 1682 1014
      rw [store_same (m := mid) (by rv_fact), store_same (by rv_fact)]
      exact memory (by shell_kept)

end BtcLean.Impl.ISA.RV64.Chain
