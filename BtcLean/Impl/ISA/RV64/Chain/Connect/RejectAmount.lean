import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectEnd
import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectParts
import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectTools

/-!
# `ConnectBlock` rejects a coinbase that pays too much

The function asks for the sum of the outputs again, writes a line into the log and records the
rejection `bad-cb-amount`.

Checked claims:

* `rejectAmount`: the call returns false, and the state has the code `BLOCK_CONSENSUS`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ConnectContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' : List (Word × Nat)} {coins : UtxoSet} {spent len total : Nat} {m heap : Memory}
  {o : RunOwn} {x : Option Hash256} {site : ConnectSite B K r pow s b e rest n c t F m}

set_option maxRecDepth 131072 in
/-- The function rejects a coinbase that pays too much. -/
theorem rejectAmount (tools : EarlyTools B lib m) (extra : RejectTools p lib H m)
    (text : Linked p CoreBlockRV64.image m) (regs : EarlyRegs r u) (u15 : u 15 = r 2 - 4208#64)
    (now : EndOpen site lib cell x coins spent F' o len heap)
    (ready : BlockReady p H pow b (r 11) (r 12) c heap)
    (pass : Consensus.checkBlockRule.check b = true)
    (all : ∃ k, V.room (r 14) m (k + total)) (few : spent + rejectRoom ≤ total) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 3844#64, u, heap⟩ (BlockRejected site total 1#64) := by
  have stack := site.stack
  unfold rejectRoom at few
  obtain ⟨some, -⟩ := checked_count pass
  obtain ⟨tx, txs, list⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp some)
  have range : tx.valueOut ≤ Consensus.maxMoney := by
    obtain ⟨-, -, -, all, -⟩ := (Consensus.checkBlockRule_check_iff b).mp pass
    exact (all tx (list ▸ .head _)).2.2.2.1
  obtain ⟨start, first, -, -, rows⟩ := (site.ready.txs.frozen now.memory.over.same).rows
  obtain ⟨⟨shown, fixed⟩, a, ptr, object⟩ := rows.at some
  simp only [list, List.getElem_cons_zero] at object
  rw [Nat.mul_zero, BitVec.add_zero] at ptr shown fixed
  have u2 := regs.u2
  have u24 := regs.u24
  obtain ⟨block, blockFixed⟩ := ready.txs.header
  have code' := connectAmount_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine leads_pause (known := fun mid => Changes [(r 2 - 2464#64, 32)] heap mid ∧
    readLE mid (r 2 - 2464#64) 8 = 12#64 ∧ readLE mid (r 2 - 2456#64) 8 = 9664896#64 ∧
    readLE mid (r 2 - 2448#64) 8 = 14#64 ∧ readLE mid (r 2 - 2440#64) 8 = 9661104#64 ∧
    TxAt p a tx mid) ⟨by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact, object⟩ ?_
  clear object
  rintro mid ⟨stores, v1, v2, v3, v4, object⟩
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 3894#64 := by subst regs'; rfl
  have w10 : w 10 = a := by subst regs'; rv_fact
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2 u15 u24
    rv_keeps)
  have w15 : w 15 = r 2 - 4208#64 := by subst regs'; rv_fact
  clear regs' u2 u15 u24
  have still := changes_frozen (p := p) stores (by simpa using by region)
  obtain ⟨now, ready⟩ := now.fresh ready stores still
    (List.forall_mem_singleton.mpr (.inl (scratch_locals (by region))))
  have low : w 2 - 128#64 = r 2 - 3248#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
  have call := leads_valueOut (r := w) (tx := tx) now.saved.host now.saved.code
    ready.money (by rw [w1]; decide) (by rw [low]; region) (w10 ▸ object) range
  clear stores still shown fixed ptr first rows code' block blockFixed
  refine leads_after call now.saved.host.keep ?_
  rw [w1, low]
  intro q out top kept stores result still
  replace v1 := (read_copied (changes_copy stores (by simpa using by region))).trans v1
  replace v2 := (read_copied (changes_copy stores (by simpa using by region))).trans v2
  replace v3 := (read_copied (changes_copy stores (by simpa using by region))).trans v3
  replace v4 := (read_copied (changes_copy stores (by simpa using by region))).trans v4
  obtain ⟨now, ready⟩ := now.fresh ready stores still
    (List.forall_mem_singleton.mpr (.inl (scratch_calls (by region))))
  have q15 := top.trans (regs.u2)
  replace regs := regs.after (w := q) (by rv_keeps)
  clear call w1 w10 w15 low kept top stores still
  have u2 := regs.u2
  have code' := connectAmount_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine leads_pause (known := fun mid => Changes [(r 2 - 2792#64, 8)] out mid)
    (by region) ?_
  intro mid stores
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 3980#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  have w16 : w 16 = r 2 - 2792#64 := by
    subst regs'
    change r 2 + 18446744073709548824#64 = r 2 - 2792#64
    bv_decide
  have w17 : w 17 = r 2 - 2800#64 := by
    subst regs'
    change r 2 + 18446744073709548816#64 = r 2 - 2800#64
    bv_decide
  have w9 : w 9 = r 2 - 2944#64 := by
    subst regs'
    change r 2 + 18446744073709548672#64 = r 2 - 2944#64
    bv_decide
  clear v1 v2 v3 v4 result
  replace regs : CleanupRegs r w := regs.cleanup.after (by
    subst regs'
    clear u2 q15
    rv_keeps)
  clear regs' u2 q15
  have still := changes_frozen (p := p) stores (by simpa using by region)
  obtain ⟨now, ready⟩ := now.fresh ready stores still
    (List.forall_mem_singleton.mpr (.inl (scratch_locals (by region))))
  have low : w 2 - 16384#64 = r 2 - 19504#64 := by rw [w2, BitVec.sub_sub]; rfl
  have roomy : ∃ k, H.room mid (k + 8) := (now.memory.over.room all (k := 8) (by omega)).imp
    fun _ h => V.room_heap h
  have logTaken : H.Owned mid (r 2 - 19504#64) 16384 := taken_part
    (now.memory.over.mine _ (.head _))
    (show Part (r 2 - 19504#64, 16384) (connectStack r) by region)
  have call := leads_write (r := w) (m := mid) .numbers rfl extra.log (by rw [w1]; decide)
    (by rw [low]; region) (by rw [low]; exact logTaken) roomy
    ⟨by rw [w16]; region, by rw [w17]; region⟩
  refine leads_handed call now.saved.host.keep ?_
  rw [w1, low]
  rintro q out2 top kept - step still2
  have fresh := ready.state.since step (List.forall_mem_singleton.mpr
    ((site.gaps _ verdict_outside).1.symm.mono
      (show Part (r 2 - 19504#64, 16384) (connectStack r) by region)))
  replace now := now.beside step still2 (List.forall_mem_singleton.mpr (end_calls (by region)))
  have q2 := top.trans w2
  have q9 := (kept 9 (by decide)).trans w9
  replace regs : CleanupRegs r q := regs.after (by rv_keeps)
  clear w9 call w1 w16 w17 low kept top step stores still still2 roomy ready w2
  have roomy : ∃ k, H.room out2 (k + 4) := (now.memory.over.room all (k := 4) (by omega)).imp
    fun _ h => V.room_heap h
  have u2 := regs.u2
  have code' := connectAmount_loaded (now.saved.code .connectBlock)
  rv_run code'
  have desk := connectDesk (a := r 2 - 1528#64) (b := r 2 - 1496#64) site now.memory.over
    (by region) (by region)
    (by region) (by region) (by region) fresh.object
  have base : ∃ k, H.room out2 (k + 24) :=
    (now.memory.over.room all (k := 24) (by omega)).imp fun _ h => V.room_heap h
  have strings : Texts p H (rejectRanges r (r 2 - 1528#64) (r 2 - 1496#64)) 0 [] out2 out2 :=
    Texts.start (.refl ..)
  have start := now
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 3998#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  have w10 : w 10 = r 2 - 1528#64 := by
    subst regs'
    change r 2 + 18446744073709550088#64 = r 2 - 1528#64
    bv_decide
  have w11 : w 11 = 0x93b198#64 := by subst regs'; rfl
  have w8 : w 8 = r 2 - 1528#64 := by
    subst regs'
    change r 2 + 18446744073709550088#64 = r 2 - 1528#64
    bv_decide
  have w9 : w 9 = r 2 - 2944#64 := by subst regs'; exact q9
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w8 w9 w10 w11
    subst regs'
    rv_keeps)
  clear regs' u2 q2 q9
  have code' := text.frozen now.memory.over.same
  have call := desk.reason (w := w) (n := 13) strings now.saved.host code' tools.cover
    tools.check.texts
    ((extra.texts.frozen now.memory.over.same).text 728 13 (by decide) (b := 0x93b198#64) rfl
      (by decide) (by decide))
    (by decide) (Texts.room strings base 1 (by decide)) (by rw [w1]; decide) w2 w10 w11
  refine leads_handed call now.saved.host.keep ?_
  rw [w1]
  rintro q out3 top kept - ⟨step, x, xat, xsize, strings⟩ still3
  replace fresh := fresh.since step
    (List.forall_mem_cons.mpr ⟨desk.stateOne.symm, List.forall_mem_singleton.mpr desk.stateGap⟩)
  replace now := now.beside step still3
    (List.forall_mem_cons.mpr ⟨.inl (scratch_objects (by region)),
      List.forall_mem_singleton.mpr (end_calls (by region))⟩)
  have q2 := top.trans w2
  have q8 := (kept 8 (by decide)).trans w8
  have q9 := (kept 9 (by decide)).trans w9
  replace regs : CleanupRegs r q := regs.after (by rv_keeps)
  have code3 := connectAmount_loaded (now.saved.code .connectBlock)
  have u2 := regs.u2
  rv_run code3
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 4016#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact q2
  have w8 : w 8 = r 2 - 1528#64 := by subst regs'; exact q8
  have w9 : w 9 = r 2 - 2944#64 := by subst regs'; exact q9
  have w10 : w 10 = r 2 - 1496#64 := by
    subst regs'
    change r 2 + 18446744073709550120#64 = r 2 - 1496#64
    bv_decide
  have w11 : w 11 = 0xae12e8#64 := by subst regs'; rfl
  have w18 : w 18 = r 2 - 1496#64 := by
    subst regs'
    change r 2 + 18446744073709550120#64 = r 2 - 1496#64
    bv_decide
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w8 w9 w10 w11 w18 q2 q8 q9
    subst regs'
    rv_keeps)
  clear regs' u2 q2 q8 q9
  have code4 := code'.frozen still3
  have call2 := desk.message (w := w) (n := 0) strings xat now.saved.host code4 tools.cover
    tools.check.texts
    ((extra.empty.frozen now.memory.over.same).text 0 0 (by decide)
      (b := 0xae12e8#64) rfl (by decide) (by decide))
    (by decide) (Texts.room strings base 1 (by decide)) (by rw [w1]; decide) w2 w10 w11
  refine leads_handed call2 now.saved.host.keep ?_
  rw [w1]
  rintro v out4 top2 kept2 - ⟨step2, y, yat, ysize, strings⟩ still4
  replace fresh := fresh.since step2
    (List.forall_mem_cons.mpr ⟨desk.stateTwo.symm, List.forall_mem_singleton.mpr desk.stateGap⟩)
  replace now := now.beside step2 still4
    (List.forall_mem_cons.mpr ⟨.inl (scratch_objects (by region)),
      List.forall_mem_singleton.mpr (end_calls (by region))⟩)
  have v2 := top2.trans w2
  have v8 := (kept2 8 (by decide)).trans w8
  have v9 := (kept2 9 (by decide)).trans w9
  have v18 := (kept2 18 (by decide)).trans w18
  replace regs : CleanupRegs r v := regs.after (by rv_keeps)
  have code5 := code3.frozen still4
  have u2 := regs.u2
  rv_run code5
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 4028#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact v2
  have w8 : w 8 = r 2 - 1528#64 := by subst regs'; exact v8
  have w9 : w 9 = r 2 - 2944#64 := by subst regs'; exact v9
  have w18 : w 18 = r 2 - 1496#64 := by subst regs'; exact v18
  have w10 : w 10 = r 12 := by
    subst regs'
    change readLE out4 (r 2 + 18446744073709548568#64) 8 = r 12
    rw [show r 2 + 18446744073709548568#64 = r 2 - 3048#64 by bv_decide]
    exact now.saved.state
  have w11 : w 11 = 1#64 := by subst regs'; rfl
  have w12 : w 12 = r 2 - 1528#64 := by
    subst regs'
    change r 2 + 18446744073709550088#64 = r 2 - 1528#64
    bv_decide
  have w13 : w 13 = r 2 - 1496#64 := by
    subst regs'
    change r 2 + 18446744073709550120#64 = r 2 - 1496#64
    bv_decide
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w8 w9 w10 w11 w12 w13 w18 v2 v8 v9 v18
    subst regs'
    rv_keeps)
  clear regs' u2 v2 v8 v9 v18
  have code6 := code'.frozen still3 |>.frozen still4
  have call3 := desk.invalid .block (w := w) strings xat yat (by rw [xsize, ysize]; decide) fresh
    now.saved.host code6 tools.cover (Texts.room strings base 2 (by decide))
    (by rw [w1]; decide) w2 w10 w11 w12 w13 (by decide)
  refine leads_handed call3 now.saved.host.keep ?_
  rw [w1]
  rintro z out5 top3 kept3 - ⟨z10, ⟨step3, short⟩, recorded⟩ still5
  replace now := now.beside step3 still5
    (List.forall_mem_cons.mpr ⟨.inr ⟨_, verdict_outside, .refl⟩,
      List.forall_mem_singleton.mpr (end_calls (by region))⟩)
  have z2 := top3.trans w2
  have z8 := (kept3 8 (by decide)).trans w8
  have z9 := (kept3 9 (by decide)).trans w9
  have z18 := (kept3 18 (by decide)).trans w18
  replace regs : CleanupRegs r z := regs.after (by rv_keeps)
  have same5 : Frozen p out2 out5 ∧ True := ⟨still3.trans still4 |>.trans still5, trivial⟩
  have code7 := code5.frozen still5
  have u2 := regs.u2
  rv_run code7
  refine leads_pause (known := fun mid => Changes [(r 2 - 3080#64, 8)] out5 mid ∧
    readLE mid (r 2 - 3080#64) 8 = 0#64) ⟨by region, by rv_fact⟩ ?_
  rintro mid ⟨stored, value⟩
  have still6 := changes_frozen (p := p) stored (by simpa using by region)
  have step4 : Since H [] [(r 2 - 3080#64, 8)] 0 out5 mid := .changes stored
    (List.forall_mem_singleton.mpr (taken_part (now.memory.over.mine _ (.head _))
      (show Part (r 2 - 3080#64, 8) (connectStack r) by region)))
  replace recorded := recorded.quiet step4
    (List.forall_mem_singleton.mpr ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), .refl⟩)
    (List.forall_mem_cons.mpr ⟨List.forall_mem_singleton.mpr (by rw [yat]; region),
      List.forall_mem_singleton.mpr (List.forall_mem_singleton.mpr (by rw [xat]; region))⟩)
    desk.stateTaken (List.forall_mem_singleton.mpr
      ((site.gaps _ verdict_outside).1.symm.mono
        (show Part (r 2 - 3080#64, 8) (connectStack r) by region)))
  replace now := now.beside step4 still6 (List.forall_mem_singleton.mpr
    (.inl ⟨_, .tail _ (.head _), show Part (r 2 - 3080#64, 8) (r 2 - 3088#64, 16) by region⟩))
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 4042#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact z2
  have w8 : w 8 = r 2 - 1528#64 := by subst regs'; exact z8
  have w10 : w 10 = r 2 - 1496#64 := by
    subst regs'
    change r 2 + 18446744073709550120#64 = r 2 - 1496#64
    bv_decide
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w8 w10 z2 z8 z9 z18
    subst regs'
    rv_keeps)
  clear regs' u2 z2 z8 z9 z18
  obtain ⟨u', v', _, _, texts⟩ := recorded.texts
  have code8 := text.frozen now.memory.over.same
  have call4 := texts.dispose (w := w) (x := y) (cell := cell) (by simp) yat
    now.saved.host code8 tools.cover desk.stack desk.stackTaken desk.two desk.twoGap
    (by rw [w1]; decide) w2 w10
  refine leads_handed call4 now.saved.host.keep ?_
  rw [w1]
  rintro q5 out6 top5 kept5 - step5 still7
  have slotTaken : H.Owned out2 (r 2 - 3080#64) 8 := taken_part
    (start.memory.over.mine _ (.head _))
    (show Part (r 2 - 3080#64, 8) (connectStack r) by region)
  have offY : ∀ g ∈ y.blocks, Apart g (r 2 - 3080#64, 8) := fun g mem =>
    (texts.new y (by simp) g mem).apart slotTaken
  have mine4 := step4.owned (step3.owned (step2.owned (step.owned slotTaken)))
  have value5 : readLE out6 (r 2 - 3080#64) 8 = 0#64 := by
    have copy := step5.kept mine4 offY (List.forall_mem_singleton.mpr (by region))
    rv_fact
  replace recorded := recorded.pop (us := []) desk step5 (by simpa [xat] using desk.oneGap)
  have s2 := top5.trans w2
  have s8 := (kept5 8 (by decide)).trans w8
  replace regs : CleanupRegs r q5 := regs.after (by rv_keeps)
  have code9 := (connectAmount_loaded (now.saved.code .connectBlock)).frozen still7
  have u2 := regs.u2
  rv_run code9
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 4052#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact s2
  have w10 : w 10 = r 2 - 1528#64 := by
    subst regs'
    change r 2 + 18446744073709550088#64 = r 2 - 1528#64
    bv_decide
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w10 s2 s8
    subst regs'
    rv_keeps)
  clear regs' u2 s2 s8
  obtain ⟨u1, v1, _, _, texts⟩ := recorded.texts
  have code10 := (text.frozen now.memory.over.same).frozen still7
  have call5 := texts.dispose (w := w) (x := x) (cell := cell) (by simp) xat
    (now.saved.host.frozen still7) code10 tools.cover desk.stack desk.stackTaken desk.one
    desk.oneGap (by rw [w1]; decide) w2 w10
  refine leads_handed call5 now.saved.host.keep ?_
  rw [w1]
  rintro q6 out7 top6 kept6 - step6 still8
  have value6 : readLE out7 (r 2 - 3080#64) 8 = 0#64 := by
    have copy := step6.kept (step5.mine mine4 offY)
      (fun g mem => (texts.new x (by simp) g mem).apart slotTaken)
      (List.forall_mem_singleton.mpr (by region))
    rv_fact
  replace recorded := recorded.pop (us := []) desk step6 (by simp)
  have t2 := top6.trans w2
  replace regs : CleanupRegs r q6 := regs.after (by rv_keeps)
  have code11 := ((connectAmount_loaded (now.saved.code .connectBlock)).frozen still7).frozen still8
  have u2 := regs.u2
  rv_run code11 210
  obtain ⟨fin, rejected⟩ := recorded.finish
  have same : Frozen p out2 out7 := same5.1.trans still6 |>.trans still7 |>.trans still8
  have done := start.beside fin same (connectDesk_places (by region) (by region))
  exact rejectEnd tools (regs.after (by rv_keeps)) done value6 rejected start.memory.mine
    start.memory.over.mine (by omega)

end BtcLean.Impl.ISA.RV64.Chain
