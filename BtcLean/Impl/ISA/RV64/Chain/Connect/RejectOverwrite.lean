import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectLeave
import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectParts
import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectTools

/-!
# `ConnectBlock` rejects a block that would overwrite unspent outputs

This is the rule of BIP30. The function writes a line into the log, records the rejection
`bad-txns-BIP30` and returns at once.

Checked claims:

* `rejectOverwrite`: the call returns false, and the state has the code `BLOCK_CONSENSUS`.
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
  {F F' : List (Word × Nat)} {spent total : Nat} {m heap : Memory} {x : Option Hash256}
  {site : ConnectSite B K r pow s b e rest n c t F m}

set_option maxRecDepth 131072 in
/-- The function rejects a block that would overwrite unspent outputs. -/
theorem rejectOverwrite (tools : EarlyTools B lib m) (extra : RejectTools p lib H m)
    (text : Linked p CoreBlockRV64.image m) (regs : EarlyRegs r u)
    (now : EarlyOpen site lib cell x spent F' [] heap)
    (all : ∃ k, V.room (r 14) m (k + total)) (few : spent + rejectRoom ≤ total) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 1032#64, u, heap⟩ (BlockRejected site total 1#64) := by
  have stack := site.stack
  unfold rejectRoom at few
  have u2 := regs.u2
  have code' := connectOverwrite_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  refine leads_pause (known := fun mid => Changes [(r 2 - 2200#64, 40)] heap mid)
    (by region) ?_
  intro mid stores
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 1116#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  have w8 : w 8 = 2248#64 := by subst regs'; rfl
  have w9 : w 9 = 4096#64 := by subst regs'; rfl
  replace regs : CleanupRegs r w := regs.cleanup.after (by
    clear u2 w1 w2 w8 w9
    subst regs'
    rv_keeps)
  clear regs' u2
  have still := changes_frozen (p := p) stores (by simpa using by region)
  have written : Since H [] [(r 2 - 2200#64, 40)] 0 heap mid := .changes stores
    (List.forall_mem_singleton.mpr (taken_part (now.state.over.mine _ (.head _))
      (show Part (r 2 - 2200#64, 40) (connectStack r) by region)))
  have fresh := now.ready.state.since written (List.forall_mem_singleton.mpr
    ((site.gaps _ verdict_outside).1.symm.mono
      (show Part (r 2 - 2200#64, 40) (connectStack r) by region)))
  obtain ⟨-, st⟩ := now.state.beside written still (List.forall_mem_singleton.mpr
    (early_locals (show Part (r 2 - 2200#64, 40) (r 2 - 3040#64, 2920) by region) (by region)))
  have low : w 2 - 16384#64 = r 2 - 19504#64 := by rw [w2, BitVec.sub_sub]; rfl
  have roomy : ∃ k, H.room mid (k + 8) := (st.over.room all (k := 8) (by omega)).imp
    fun _ h => V.room_heap h
  have logTaken : H.Owned mid (r 2 - 19504#64) 16384 := taken_part
    (st.over.mine _ (.head _))
    (show Part (r 2 - 19504#64, 16384) (connectStack r) by region)
  have call := leads_write (r := w) (m := mid) .plain rfl extra.log (by rw [w1]; decide)
    (by rw [low]; region) (by rw [low]; exact logTaken) roomy trivial
  refine leads_handed call st.saved.host.keep ?_
  rw [w1, low]
  rintro q out2 top kept - step still2
  replace fresh := fresh.since step (List.forall_mem_singleton.mpr
    ((site.gaps _ verdict_outside).1.symm.mono
      (show Part (r 2 - 19504#64, 16384) (connectStack r) by region)))
  obtain ⟨-, st⟩ := st.beside step still2 (List.forall_mem_singleton.mpr
    (early_calls (show Part (r 2 - 19504#64, 16384) (r 2 - 1051696#64, 1048600) by region)))
  have q2 := top.trans w2
  have q8 := (kept 8 (by decide)).trans w8
  have q9 := (kept 9 (by decide)).trans w9
  replace regs : CleanupRegs r q := regs.after (by rv_keeps)
  clear w8 w9 call w1 w2 low kept top step stores still still2 roomy written logTaken
  have u2 := regs.u2
  have code' := connectOverwrite_loaded (st.saved.code .connectBlock)
  rv_run code'
  have desk := connectDesk (a := r 2 - 872#64) (b := r 2 - 496#64) site st.over (by region)
    (by region)
    (by region) (by region) (by region) fresh.object
  have base : ∃ k, H.room out2 (k + 24) :=
    (st.over.room all (k := 24) (by omega)).imp fun _ h => V.room_heap h
  have strings : Texts p H (rejectRanges r (r 2 - 872#64) (r 2 - 496#64)) 0 [] out2 out2 :=
    Texts.start (.refl ..)
  have start := st
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 1132#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  have w10 : w 10 = r 2 - 872#64 := by
    subst regs'
    change r 2 + 18446744073709550744#64 = r 2 - 872#64
    bv_decide
  have w11 : w 11 = 0x93afa8#64 := by subst regs'; rfl
  have w8 : w 8 = r 2 - 872#64 := by
    subst regs'
    change r 2 + 18446744073709550744#64 = r 2 - 872#64
    bv_decide
  have w9 : w 9 = 4096#64 := by subst regs'; exact q9
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w8 w9 w10 w11
    subst regs'
    rv_keeps)
  clear regs' u2 q2 q9
  have code' := text.frozen st.over.same
  have call := desk.reason (w := w) (n := 14) strings st.saved.host code' tools.cover
    tools.check.texts
    ((extra.texts.frozen st.over.same).text 232 14 (by decide) (b := 0x93afa8#64) rfl
      (by decide) (by decide))
    (by decide) (Texts.room strings base 1 (by decide)) (by rw [w1]; decide) w2 w10 w11
  refine leads_handed call st.saved.host.keep ?_
  rw [w1]
  rintro q out3 top kept - ⟨step, x, xat, xsize, strings⟩ still3
  replace fresh := fresh.since step
    (List.forall_mem_cons.mpr ⟨desk.stateOne.symm, List.forall_mem_singleton.mpr desk.stateGap⟩)
  obtain ⟨-, st⟩ := st.beside step still3 (List.forall_mem_cons.mpr
    ⟨early_locals (show Part (r 2 - 872#64, 32) (r 2 - 3040#64, 2920) by region) (by region),
      List.forall_mem_singleton.mpr (early_calls (by region))⟩)
  have q2 := top.trans w2
  have q8 := (kept 8 (by decide)).trans w8
  have q9 := (kept 9 (by decide)).trans w9
  replace regs : CleanupRegs r q := regs.after (by rv_keeps)
  have code3 := connectOverwrite_loaded (st.saved.code .connectBlock)
  have u2 := regs.u2
  rv_run code3
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 1154#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact q2
  have w8 : w 8 = r 2 - 872#64 := by subst regs'; exact q8
  have w9 : w 9 = 4096#64 := by subst regs'; exact q9
  have w10 : w 10 = r 2 - 496#64 := by
    subst regs'
    change r 2 + 18446744073709551120#64 = r 2 - 496#64
    bv_decide
  have w11 : w 11 = 0xae12e8#64 := by subst regs'; rfl
  have w18 : w 18 = r 2 - 496#64 := by
    subst regs'
    change r 2 + 18446744073709551120#64 = r 2 - 496#64
    bv_decide
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w8 w9 w10 w11 w18 q2 q8 q9
    subst regs'
    rv_keeps)
  clear regs' u2 q2 q8 q9
  have code4 := code'.frozen still3
  have call2 := desk.message (w := w) (n := 0) strings xat st.saved.host code4 tools.cover
    tools.check.texts
    ((extra.empty.frozen st.over.same).text 0 0 (by decide)
      (b := 0xae12e8#64) rfl (by decide) (by decide))
    (by decide) (Texts.room strings base 1 (by decide)) (by rw [w1]; decide) w2 w10 w11
  refine leads_handed call2 st.saved.host.keep ?_
  rw [w1]
  rintro v out4 top2 kept2 - ⟨step2, y, yat, ysize, strings⟩ still4
  replace fresh := fresh.since step2
    (List.forall_mem_cons.mpr ⟨desk.stateTwo.symm, List.forall_mem_singleton.mpr desk.stateGap⟩)
  obtain ⟨-, st⟩ := st.beside step2 still4 (List.forall_mem_cons.mpr
    ⟨early_locals (show Part (r 2 - 496#64, 32) (r 2 - 3040#64, 2920) by region) (by region),
      List.forall_mem_singleton.mpr (early_calls (by region))⟩)
  have v2 := top2.trans w2
  have v8 := (kept2 8 (by decide)).trans w8
  have v9 := (kept2 9 (by decide)).trans w9
  have v18 := (kept2 18 (by decide)).trans w18
  replace regs : CleanupRegs r v := regs.after (by rv_keeps)
  have code5 := code3.frozen still4
  have u2 := regs.u2
  rv_run code5
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 1166#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact v2
  have w8 : w 8 = r 2 - 872#64 := by subst regs'; exact v8
  have w9 : w 9 = 4096#64 := by subst regs'; exact v9
  have w18 : w 18 = r 2 - 496#64 := by subst regs'; exact v18
  have w10 : w 10 = r 12 := by
    subst regs'
    change readLE out4 (r 2 + 18446744073709548568#64) 8 = r 12
    rw [show r 2 + 18446744073709548568#64 = r 2 - 3048#64 by bv_decide]
    exact st.saved.state
  have w11 : w 11 = 1#64 := by subst regs'; rfl
  have w12 : w 12 = r 2 - 872#64 := by
    subst regs'
    change r 2 + 18446744073709550744#64 = r 2 - 872#64
    bv_decide
  have w13 : w 13 = r 2 - 496#64 := by
    subst regs'
    change r 2 + 18446744073709551120#64 = r 2 - 496#64
    bv_decide
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w8 w9 w10 w11 w12 w13 w18 v2 v8 v9 v18
    subst regs'
    rv_keeps)
  clear regs' u2 v2 v8 v9 v18
  have code6 := code'.frozen still3 |>.frozen still4
  have call3 := desk.invalid .block (w := w) strings xat yat (by rw [xsize, ysize]; decide) fresh
    st.saved.host code6 tools.cover (Texts.room strings base 2 (by decide))
    (by rw [w1]; decide) w2 w10 w11 w12 w13 (by decide)
  refine leads_handed call3 st.saved.host.keep ?_
  rw [w1]
  rintro z out5 top3 kept3 - ⟨z10, ⟨step3, short⟩, recorded⟩ still5
  obtain ⟨-, st⟩ := st.beside step3 still5 (List.forall_mem_cons.mpr
    ⟨early_outside verdict_outside .refl,
      List.forall_mem_singleton.mpr (early_calls (by region))⟩)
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
    (List.forall_mem_singleton.mpr (taken_part (st.over.mine _ (.head _))
      (show Part (r 2 - 3080#64, 8) (connectStack r) by region)))
  replace recorded := recorded.quiet step4
    (List.forall_mem_singleton.mpr ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), .refl⟩)
    (List.forall_mem_cons.mpr ⟨List.forall_mem_singleton.mpr (by rw [yat]; region),
      List.forall_mem_singleton.mpr (List.forall_mem_singleton.mpr (by rw [xat]; region))⟩)
    desk.stateTaken (List.forall_mem_singleton.mpr
      ((site.gaps _ verdict_outside).1.symm.mono
        (show Part (r 2 - 3080#64, 8) (connectStack r) by region)))
  obtain ⟨-, st⟩ := st.beside step4 still6 (List.forall_mem_singleton.mpr
    (early_slots (show Part (r 2 - 3080#64, 8) (r 2 - 3088#64, 32) by region)))
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 1180#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact z2
  have w8 : w 8 = r 2 - 872#64 := by subst regs'; exact z8
  have w10 : w 10 = r 2 - 496#64 := by
    subst regs'
    change r 2 + 18446744073709551120#64 = r 2 - 496#64
    bv_decide
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w8 w10 z2 z8 z9 z18
    subst regs'
    rv_keeps)
  clear regs' u2 z2 z8 z9 z18
  obtain ⟨u', v', _, _, texts⟩ := recorded.texts
  have code8 := text.frozen st.over.same
  have call4 := texts.dispose (w := w) (x := y) (cell := cell) (by simp) yat
    st.saved.host code8 tools.cover desk.stack desk.stackTaken desk.two desk.twoGap
    (by rw [w1]; decide) w2 w10
  refine leads_handed call4 st.saved.host.keep ?_
  rw [w1]
  rintro q5 out6 top5 kept5 - step5 still7
  have slotTaken : H.Owned out2 (r 2 - 3080#64) 8 := taken_part
    (start.over.mine _ (.head _))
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
  have code9 := (connectOverwrite_loaded (st.saved.code .connectBlock)).frozen still7
  have u2 := regs.u2
  rv_run code9
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 1190#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact s2
  have w10 : w 10 = r 2 - 872#64 := by
    subst regs'
    change r 2 + 18446744073709550744#64 = r 2 - 872#64
    bv_decide
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w10 s2 s8
    subst regs'
    rv_keeps)
  clear regs' u2 s2 s8
  obtain ⟨u1, v1, _, _, texts⟩ := recorded.texts
  have code10 := (text.frozen st.over.same).frozen still7
  have call5 := texts.dispose (w := w) (x := x) (cell := cell) (by simp) xat
    (st.saved.host.frozen still7) code10 tools.cover desk.stack desk.stackTaken desk.one
    desk.oneGap (by rw [w1]; decide) w2 w10
  refine leads_handed call5 st.saved.host.keep ?_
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
  have code11 := ((connectOverwrite_loaded (st.saved.code .connectBlock)).frozen still7).frozen
    still8
  have u2 := regs.u2
  rv_run code11
  obtain ⟨fin, rejected⟩ := recorded.finish
  have same : Frozen p out2 out7 := same5.1.trans still6 |>.trans still7 |>.trans still8
  obtain ⟨-, done⟩ := start.beside fin same (connectDesk_early (by region) (by region))
  exact rejectLeave site done (regs.after (by rv_keeps)) value6 rejected start.over.mine (by omega)

end BtcLean.Impl.ISA.RV64.Chain
