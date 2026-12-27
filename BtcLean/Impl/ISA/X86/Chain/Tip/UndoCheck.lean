import BtcLean.Impl.ISA.X86.Chain.Tip.UndoRead

/-!
  # `DisconnectTip` on x86-64 removes the effect of the block

  Checked claims:
  * `leads_undoCheck`: the program compares the hash of the last block of the view with that of the
    tip, and it removes the effect of the tip from the view.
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
  {K : ChainPlace} {T : TipPlace} {fs a d e s : Word} {c most n : Nat} {m0 m mid : Memory}
  {r u : Nat → Word} {g : Flags} {i : Stage} {V : ChainView} {R ts : List (Word × Nat)}
  {xs : List Word} {post : State → Prop}

/-- The four words of a hash. -/
private theorem hash_words (h : HashIs T e a mid) :
    readLE mid a 8 = T.hash e 0 ∧ readLE mid (a + 8#64) 8 = T.hash e 1 ∧
      readLE mid (a + 16#64) 8 = T.hash e 2 ∧ readLE mid (a + 24#64) 8 = T.hash e 3 :=
  ⟨by have := h 0 (by decide); rwa [Nat.mul_zero, BitVec.add_zero] at this, h 1 (by decide),
    h 2 (by decide), h 3 (by decide)⟩

set_option maxRecDepth 65536 in
/-- The program checks that the view shows the coins after the tip, and it removes the effect of
the tip from the view. -/
theorem leads_undoCheck (entry : UndoEntry p lib H C K T fs c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T fs r m i V R ts ts
      ⟨V.active, undoLayer r V.active, undoHeld e s 1, []⟩ V (undoRest r) n mid)
    (kept : UndoKept K r e s T.pool T.verdict u mid) (u4 : u 4 = r 4 - 760#64)
    (u13 : u 13 = (undoView r).1) (enough : n + (c + c) ≤ undoRoom c most)
    (next : ∀ q g heap, q 4 = r 4 - 760#64 → q 13 = (undoView r).1 →
      UndoKept K r e s T.pool T.verdict q heap →
      UndoState p lib H C K T fs r m i V R ts ts
        ⟨V.active, undoLayer r (xs ++ [d]), undoHeld e s 1, []⟩ V (undoRest r) (n + c + c) heap →
        Leads p lib ⟨coreAMD64DisconnectTipBase + 778#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectTipBase + 535#64, u, g, mid, fs⟩ post := by
  have last : V.active.getLast? = some e := by rw [entry.active]; simp
  have stack : Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) := by
    have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
    have all := entry.ready.stack
    rwa [base] at all
  have ⟨saved, later⟩ := state.base entry.ready.later
  have ⟨host, _⟩ := saved
  have ⟨tip, _⟩ := id state
  obtain ⟨V', R', calm, run⟩ := tip
  have ⟨shownEntry, a, value, nonzero, shownHash, hash⟩ :=
    entry.calls.hashes run.run.node entry.tip
  have code' := (entry.act.frozen later) .disconnectTip
  have frame := kept.frame
  have tipReg := kept.tip
  x_run code'
  rw [ite_eq_right nonzero]
  x_run code'
  have ⟨w0, w1, w2, w3⟩ := hash_words hash
  refine leads_pause (known := fun fin => Changes [undoHash r, (r 4 - 768#64, 8)] mid fin ∧
    HashIs T e (undoHash r).1 fin ∧
      readLE fin (r 4 - 768#64) 8 = coreAMD64DisconnectTipBase + 586#64)
    ⟨by region, fun j lt => ?_, by x_fact; rfl⟩ ?_
  · interval_cases j <;> x_fact
  clear code'
  rintro heap ⟨step, named, back⟩
  have deep : Part (r 4 - 768#64, 8) (undoDeep r) := by region
  have hashed : UndoState p lib H C K T fs r m i V R ts ts
      ⟨V.active, undoLayer r V.active, undoHeld e s 1, []⟩ V (undoRest r) n heap := by
    have form : undoRest r = undoRest r ++ [] := by simp
    rw [form] at state ⊢
    refine state.aside (k := 0) (.changes step (List.forall_mem_cons.mpr
      ⟨state.1.owned (by simp), List.forall_mem_singleton.mpr
        (used_part (run.run.node.owned _ (.head _)) deep)⟩))
      (changes_frozen (p := user p) step (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨show RV64.Span (writes p) (r 4 - 616#64) 32 by region,
          show RV64.Span (writes p) (r 4 - 768#64) 8 by region⟩)) ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨.inr ⟨undoHash r, by simp, .refl⟩, .inl deep⟩
  have slots : Copy mid heap (r 4 - 760#64) (r 4 - 760#64) 64 := changes_copy step (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨show Apart (r 4 - 616#64, 32) (r 4 - 760#64, 64) by region,
      show Apart (r 4 - 768#64, 8) (r 4 - 760#64, 64) by region⟩)
  have still : UndoKept K r e s T.pool T.verdict u heap := by
    obtain ⟨u5, u12, u3, u15, df, one, two, three⟩ := kept
    exact ⟨u5, u12, u3, u15, df, by x_fact, by x_fact, by x_fact⟩
  refine leads_undoCall entry (as := [undoLow r, undoPair r, undoVector r]) (X := [undoBest r])
    (bs := [undoHash r, (r 4 - 656#64, 8), (r 4 - 584#64, 64), (r 4 - 1048568#64, 3328)])
    hashed (still.moved (by x_keeps)) (by simp) (by x_fact) back
    (by unfold Canonical; decide) (by omega)
    (fun _ _ _ ready => entry.calls.bests ready rfl last (by region) (by x_fact) (by x_fact))
    (fun _ _ _ _ h => h.2.1 ▸ List.pairwise_singleton _ _)
    fun f' q g E out q4 kept more state ⟨phase, same, best⟩ settled => ?_
  subst phase same
  have copy : Copy heap out (r 4 - 616#64) (r 4 - 616#64) 32 :=
    settled.copies (undoHash r) (by simp)
  have ⟨a0, a1, a2, a3⟩ := hash_words best
  have ⟨b0, b1, b2, b3⟩ := hash_words (a := r 4 - 616#64) named
  have c0 : readLE out (r 4 - 616#64) 8 = T.hash e 0 := by x_fact
  have c1 : readLE out (r 4 - 616#64 + 8#64) 8 = T.hash e 1 := by x_fact
  have c2 : readLE out (r 4 - 616#64 + 16#64) 8 = T.hash e 2 := by x_fact
  have c3 : readLE out (r 4 - 616#64 + 24#64) 8 = T.hash e 3 := by x_fact
  clear copy
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .disconnectTip
  have frame := kept.frame
  x_run code'
  x_run code'
  have state' := kept.state
  have body := kept.body
  have tipReg' := kept.tip
  have q13 : q 13 = (undoView r).1 := more.1.trans (by x_fact)
  x_run code'
  refine leads_undoPush entry state kept (by x_keeps) rfl fun heap' state kept back _ => ?_
  refine leads_undoBare entry state kept (by simp) (by x_fact) back
    (by unfold Canonical; decide) (by omega) (fun V' _ calm ready =>
      entry.calls.undoes (h := ⟨e, s + 16#64, s, 1⟩) (v := (undoView r).1) (xs := xs) (d := d)
        (e := e) ready rfl rfl (by simp [undoLayer, entry.active]) entry.old entry.tip
          entry.link (by x_fact) (by x_fact) (by x_fact) (by x_fact))
    fun q' g' out q4' kept' more' state' good settled => ?_
  have ⟨_, later'⟩ := state'.base entry.ready.later
  have code' := (entry.act.frozen later') .disconnectTip
  x_run code'
  rw [ite_eq_left good]
  exact next q' _ out q4' (more'.1.trans (by x_fact)) kept' state'

end BtcLean.Impl.ISA.X86.Chain
