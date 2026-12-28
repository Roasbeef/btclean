import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyCheck

/-!
  # Core's `ConnectTip` on x86-64 marks the entry of a block that does not fit

  Checked claims:
  * `leads_applyFails`: the program calls `InvalidBlockFound`.
  * `leads_applyMark`: the verdict is that of an invalid block, and so the program marks the entry.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady ApplyCalls TipRun TipState TipReady
  TipTurns TipDoes
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang fs x y d e b t code ret v : Word}
  {c k z n : Nat} {m0 m mid : Memory} {r u : Nat → Word} {g : Flags} {i : Stage}
  {V W X : ChainView} {R ts us own : List (Word × Nat)} {f : TipPhase} {h : TipBlock}
  {post : State → Prop}

/-- A failed entry is also a failed entry of a state before steps that keep the candidates and the
flags. -/
private theorem failed_after (calm : Calm K V W) (failed : TipFailed K W e X) :
    TipFailed K V e X :=
  ⟨failed.1.trans calm.1, by rw [failed.2.1, calm.2.tips],
    fun a mem other => (failed.2.2.1 a mem other).trans (calm.2.flags a mem), failed.2.2.2⟩

/-- The program calls `InvalidBlockFound`. -/
theorem leads_applyFails
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i 1#64 code us f V own n mid)
    (low : applyLow r ∈ own) (u4 : u 4 = r 4 - 1488#64) (df : Forward u)
    (back : readLE mid (r 4 - 1488#64) 8 = ret) (link : Canonical ret)
    (enough : n + c ≤ applyRoom c z) (bad : code ≠ 5#64) (held : f.held = some h)
    (layer : f.layer = some ⟨v, none⟩) (known : h.entry ∈ K.known) (u7 : u 7 = K.state)
    (u6 : u 6 = h.entry) (u2 : u 2 = T.verdict)
    (next : ∀ q g' heap us' W, q 4 = r 4 - 1480#64 → Keeps saved q u → Forward q →
      Copy mid heap (r 4 - 1480#64) (r 4 - 1480#64) 64 → TipFailed K V h.entry W →
        ApplyState p lib H C K T fs r m V R ts i 1#64 code us' f W own (n + c) heap →
          RangesKept H own mid heap → Leads p lib ⟨ret, q, g', heap, fs⟩ post) :
    Leads p lib ⟨4166032#64, u, g, mid, fs⟩ post := by
  obtain ⟨⟨V', R', calm, run⟩, reason⟩ := state
  have form (us : List (Word × Nat)) :
      (own ++ verdictParts T.verdict us).Perm ([] ++ (verdictParts T.verdict us ++ own)) := by
    rw [List.nil_append]
    exact List.perm_append_comm
  replace run := run.perm (form us)
  have at_ : readLE mid (u 4) 8 = ret := by rw [u4]; exact back
  have ⟨top, deep⟩ := apply_callee entry u4
  have stack := apply_stack u4
  have ready := run.ready stack (at_ ▸ link) top df deep (room_less entry.ready.room enough)
  refine leads_handed (entry.calls.fails { ready with later := entry.ready.later.trans ready.later }
      reason bad held layer known u7 u6 u2) run.saved.1.keep
    fun q g' heap q4 saves forward _ ⟨i', W, R'', E, step⟩ same => ?_
  obtain ⟨rfl, failed, us', rfl, reason'⟩ := step.out
  obtain ⟨run', _⟩ := run.call step same stack reason'.pairwise
  have settled := run.called step stack
  have used : RangesKept H own mid heap := settled.mono fun q mem => .tail _ mem
  have q4' : q 4 = r 4 - 1480#64 := by
    rw [q4, u4, show r 4 - 1488#64 + 8#64 = r 4 - 1480#64 by bv_decide]
  rw [at_]
  exact next q g' heap us' W q4' saves forward (used.copies _ low) (failed_after calm failed)
    ⟨⟨W, R'', .refl, run'.perm (form us').symm⟩, reason'⟩ used

set_option maxRecDepth 65536 in
/-- The program marks the entry of the block as a failed one. -/
theorem leads_applyMark
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i 1#64 code us
      ⟨V.active, applyLayer r none, applyHeld e b t, []⟩ V (applyRest r) n mid)
    (kept : ApplyKept K T r e b t u mid) (u4 : u 4 = r 4 - 1480#64)
    (bad : code ≠ 5#64) (enough : n + c ≤ applyRoom c z)
    (next : ∀ q g' heap us' W, q 4 = r 4 - 1480#64 → q 15 = u 15 → ApplyKept K T r e b t q heap →
      TipFailed K V e W → ApplyState p lib H C K T fs r m V R ts i 1#64 code us'
        ⟨V.active, applyLayer r none, applyHeld e b t, []⟩ W (applyRest r) (n + c) heap →
          Leads p lib ⟨coreAMD64ConnectTipBase + 531#64, q, g', heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 520#64, u, g, mid, fs⟩ post := by
  have ⟨saved, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have reason := state.2
  have mode := reason.mode
  have object := reason.object
  have word : RV64.Span (reads p) T.verdict 4 := by
    have := object.read.field 0 4 (by omega)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have u13 := kept.verdict
  have chainstate := kept.state
  have df := kept.forward
  have frame := kept.frame
  have entry12 := kept.entry
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  x_run code'
  x_run code'
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back used => ?_
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  refine leads_applyFails entry (ret := coreAMD64ConnectTipBase + 3362#64) (h := ⟨e, b, t, 1⟩)
    state (by simp) (by x_fact) (by x_fact) back (by unfold Canonical; decide) enough bad rfl rfl
    entry.known (by x_fact) (by x_fact) (by x_fact)
      fun q g' out us' W q4 saves forward copy failed state used' => ?_
  replace kept := kept.copied (q := q) (by x_keeps) forward
    fun i lt => (copy i lt).trans (pushed i lt)
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  x_run code' 531
  exact next q _ _ us' W q4 (by x_fact) kept failed state

end BtcLean.Impl.ISA.X86.Chain
