import BtcLean.Impl.ISA.RV64.Chain.Connect.ChecksDrop
import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectCopy
import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectEnd
import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectParts
import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectTools
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunDiscard
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunState

/-!
# `ConnectBlock` rejects a transaction with a script that fails

The function copies the reason and the message of the state of the transaction into the state of
the block. It writes a line into the log with the hash of the transaction and the texts of the
state, returns all these strings, destroys the empty vector of checks and leaves.

Checked claims:

* `rejectScripts`: the call returns false, and the state has the code `BLOCK_CONSENSUS`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ConnectContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u : Nat → Word} {a cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' F₁ : List (Word × Nat)} {coins : UtxoSet} {spent len total : Nat}
  {m m₁ heap : Memory} {o : RunOwn} {site : ConnectSite B K r pow s b e rest n c t F m}

set_option maxRecDepth 131072 in
/-- The function rejects a transaction with a script that fails. -/
theorem rejectScripts (tools : EarlyTools B lib m) (extra : RejectTools p lib H m)
    (text : Linked p CoreBlockRV64.image m) (regs : CleanupRegs r u) (u8 : u 8 = a)
    (hashShown : Shown p.readable 1 (a + 57#64, 32))
    (now : EndOpen site lib cell none coins spent F' o len heap)
    (ready : BlockReady p H pow b (r 11) (r 12) c heap)
    (refused : RefusedState p H (txState r) F₁ m₁ heap)
    (sep : ∀ g ∈ F' ++ (o.ranges ++ connectStack r :: (K.ranges ++ connectOutside r n)),
      g ∈ F₁ ∨ H.Owned m₁ g.1 g.2)
    (used : ∀ x, H.taken m x → Outside F x → H.taken m₁ x)
    (none1 : readLE heap (r 2 - 2152#64) 8 = 0#64)
    (none2 : readLE heap (r 2 - 2144#64) 8 = 0#64)
    (all : ∃ k, V.room (r 14) m (k + total)) (few : spent + rejectRoom ≤ total) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 7042#64, u, heap⟩ (BlockRejected site total 1#64) := by
  have stack := site.stack
  unfold rejectRoom at few
  have u2 := regs.u2
  -- the strings of the state of the transaction and their blocks
  obtain ⟨nr, nm, bs, cs, reason, message, small1, small2, away, cross⟩ := refused.texts
  rw [show txState r + 8#64 = r 2 - 488#64 by unfold txState; bv_decide] at reason
  rw [show txState r + 40#64 = r 2 - 456#64 by unfold txState; bv_decide] at message
  have live : ∀ q ∈ bs ++ cs, 0 < q.2 ∧ H.Owned heap q.1 q.2 := fun q mem =>
    (List.mem_append.mp mem).elim (reason.used q) (message.used q)
  have foreign : ∀ q ∈ bs ++ cs,
      ∀ g ∈ F' ++ (o.ranges ++ connectStack r :: (K.ranges ++ connectOutside r n)),
        Apart q g := fun q mem g from_ => by
    rcases sep g from_ with one | own
    · exact ((away q mem).2 g one).symm
    · exact (away q mem).1.apart own
  have made : ∀ q ∈ bs ++ cs, ∀ y, H.taken m y → Outside F y → ¬Hits q y := fun q mem y own gap
      hit => (away q mem).1 y hit (used y own gap)
  have stacked : connectStack r ∈
      F' ++ (o.ranges ++ connectStack r :: (K.ranges ++ connectOutside r n)) :=
    List.mem_append_right _ (List.mem_append_right _ (.head _))
  have mine : H.Owned heap (connectStack r).1 (connectStack r).2 := now.memory.over.mine _ (.head _)
  have reasonPart : Part (r 2 - 488#64, 32) (connectStack r) := by
    show Part (r 2 - 488#64, 32) (connectStack r)
    region
  have messagePart : Part (r 2 - 456#64, 32) (connectStack r) := by
    show Part (r 2 - 456#64, 32) (connectStack r)
    region
  have belowPart : Part (r 2 - 3120#64 - 4272#64, 4272) (connectStack r) := by region
  have desk := connectDesk (a := r 2 - 1656#64) (b := r 2 - 1624#64) site now.memory.over
    (by region) (by region) (by region) (by region) (by region) ready.state.object
  have base : ∃ k, H.room heap (k + 24) :=
    (now.memory.over.room all (k := 24) (by omega)).imp fun _ h => V.room_heap h
  have strings : Texts p H (rejectRanges r (r 2 - 1656#64) (r 2 - 1624#64)) 0 [] heap heap :=
    Texts.start (.refl ..)
  have start := now
  have code' := connectScripts_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 7076#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  have w8 : w 8 = a := by subst regs'; exact u8
  have w9 : w 9 = 4096#64 := by subst regs'; rfl
  have w10 : w 10 = r 2 - 1656#64 := by subst regs'; rv_fact
  have w11 : w 11 = r 2 - 488#64 := by subst regs'; rv_fact
  have w19 : w 19 = r 2 - 1656#64 := by subst regs'; rv_fact
  have w22 : w 22 = r 2 - 456#64 := by subst regs'; rv_fact
  have w23 : w 23 = r 2 - 488#64 := by subst regs'; rv_fact
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 u8 w1 w2 w8 w9 w10 w11 w19 w22 w23
    subst regs'
    rv_keeps)
  clear regs' u2 u8
  have codeB := text.frozen now.memory.over.same
  have copyA := strings.copyFrom (w := w) (sp := r 2 - 3120#64) (d := r 2 - 1656#64)
    (e := r 2 - 488#64) (cell := cell) now.saved.host codeB tools.cover reason small1
    (fun q mem => ⟨((foreign q (List.mem_append_left _ mem) _ stacked).symm).mono belowPart,
      ((foreign q (List.mem_append_left _ mem) _ stacked).symm).mono
        (show Part (r 2 - 1656#64, 32) (connectStack r) by region)⟩)
    (taken_part mine reasonPart) (by region) (by region) desk.stack desk.stackTaken
    desk.stackIn desk.one desk.oneTaken desk.oneIn desk.oneGap (by region) (by simp)
    (Texts.room strings base 1 (by decide)) (by rw [w1]; decide) w2 w10 w11
  refine leads_handed copyA now.saved.host.keep ?_
  rw [w1]
  rintro q out top kept - ⟨step, x, xat, xsize, strings⟩ still1
  have message1 : StringAt p H (r 2 - 456#64) nm cs out := message.since step
    (taken_part mine messagePart)
    (List.forall_mem_cons.mpr ⟨by region, List.forall_mem_singleton.mpr (by region)⟩)
  replace ready := ready.state.since step
    (List.forall_mem_cons.mpr ⟨desk.stateOne.symm, List.forall_mem_singleton.mpr desk.stateGap⟩)
  replace now := now.beside step still1
    (List.forall_mem_cons.mpr ⟨.inl (scratch_objects (by region)),
      List.forall_mem_singleton.mpr (end_calls (by region))⟩)
  have q2 := top.trans w2
  have q8 := (kept 8 (by decide)).trans w8
  have q9 := (kept 9 (by decide)).trans w9
  have q19 := (kept 19 (by decide)).trans w19
  have q22 := (kept 22 (by decide)).trans w22
  have q23 := (kept 23 (by decide)).trans w23
  replace regs : CleanupRegs r q := regs.after (by rv_keeps)
  clear w1 w10 w11 w19 w22 w23 w2 w8 w9 kept top copyA
  have u2 := regs.u2
  have code2 := connectScripts_loaded (now.saved.code .connectBlock)
  rv_run code2
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 7092#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  have w8 : w 8 = a := by subst regs'; rv_fact
  have w9 : w 9 = 4096#64 := by subst regs'; rv_fact
  have w10 : w 10 = r 2 - 1624#64 := by subst regs'; rv_fact
  have w11 : w 11 = r 2 - 456#64 := by subst regs'; rv_fact
  have w19 : w 19 = r 2 - 1656#64 := by subst regs'; rv_fact
  have w20 : w 20 = r 2 - 1624#64 := by subst regs'; rv_fact
  have w22 : w 22 = r 2 - 456#64 := by subst regs'; rv_fact
  have w23 : w 23 = r 2 - 488#64 := by subst regs'; rv_fact
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w8 w9 w10 w11 w19 w20 w22 w23 q2 q8 q9 q19 q22 q23
    subst regs'
    rv_keeps)
  clear regs' u2 q2 q8 q9 q19 q22 q23
  have codeB2 := codeB.frozen still1
  have copyB := strings.copyFrom (w := w) (sp := r 2 - 3120#64) (d := r 2 - 1624#64)
    (e := r 2 - 456#64) (cell := cell) now.saved.host codeB2 tools.cover message1 small2
    (fun q mem => ⟨((foreign q (List.mem_append_right _ mem) _ stacked).symm).mono belowPart,
      ((foreign q (List.mem_append_right _ mem) _ stacked).symm).mono
        (show Part (r 2 - 1624#64, 32) (connectStack r) by region)⟩)
    (step.owned (taken_part mine messagePart)) (by region) (by region) desk.stack
    desk.stackTaken desk.stackIn desk.two desk.twoTaken desk.twoIn desk.twoGap
    (by region) (by simpa [xat] using ⟨desk.slots.symm, desk.oneGap⟩)
    (Texts.room strings base 1 (by decide)) (by rw [w1]; decide) w2 w10 w11
  refine leads_handed copyB now.saved.host.keep ?_
  rw [w1]
  rintro q out2 top kept - ⟨step2, y, yat, ysize, strings⟩ still2
  replace ready := ready.since step2
    (List.forall_mem_cons.mpr ⟨desk.stateTwo.symm, List.forall_mem_singleton.mpr desk.stateGap⟩)
  replace now := now.beside step2 still2
    (List.forall_mem_cons.mpr ⟨.inl (scratch_objects (by region)),
      List.forall_mem_singleton.mpr (end_calls (by region))⟩)
  have q2 := top.trans w2
  have q8 := (kept 8 (by decide)).trans w8
  have q9 := (kept 9 (by decide)).trans w9
  have q19 := (kept 19 (by decide)).trans w19
  have q20 := (kept 20 (by decide)).trans w20
  have q22 := (kept 22 (by decide)).trans w22
  have q23 := (kept 23 (by decide)).trans w23
  replace regs : CleanupRegs r q := regs.after (by rv_keeps)
  clear w1 w2 w8 w9 w10 w11 w19 w20 w22 w23 kept top copyB
  have u2 := regs.u2
  have pointer := now.saved.state
  have code3 := connectScripts_loaded (now.saved.code .connectBlock)
  rv_run code3
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 7106#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  have w8 : w 8 = a := by subst regs'; rv_fact
  have w9 : w 9 = 4096#64 := by subst regs'; rv_fact
  have w10 : w 10 = r 12 := by subst regs'; rv_fact
  have w11 : w 11 = 1#64 := by subst regs'; rfl
  have w12 : w 12 = r 2 - 1656#64 := by subst regs'; rv_fact
  have w13 : w 13 = r 2 - 1624#64 := by subst regs'; rv_fact
  have w19 : w 19 = r 2 - 1656#64 := by subst regs'; rv_fact
  have w20 : w 20 = r 2 - 1624#64 := by subst regs'; rv_fact
  have w21 : w 21 = r 12 := by subst regs'; rv_fact
  have w22 : w 22 = r 2 - 456#64 := by subst regs'; rv_fact
  have w23 : w 23 = r 2 - 488#64 := by subst regs'; rv_fact
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w8 w9 w10 w11 w12 w13 w19 w20 w21 w22 w23 q2 q8 q9 q19 q20 q22 q23
    subst regs'
    rv_keeps)
  clear regs' u2 q2 q8 q9 q19 q20 q22 q23 pointer
  have codeB3 := codeB2.frozen still2
  have invalid := desk.invalid .block (w := w) strings xat yat
    ⟨by rw [xsize]; exact small1, by rw [ysize]; exact small2⟩ ready
    now.saved.host codeB3 tools.cover (Texts.room strings base 2 (by decide))
    (by rw [w1]; decide) w2 w10 w11 w12 w13 (by decide)
  refine leads_handed invalid now.saved.host.keep ?_
  rw [w1]
  rintro z out3 top kept - ⟨-, ⟨step3, -⟩, recorded⟩ still3
  replace now := now.beside step3 still3
    (List.forall_mem_cons.mpr ⟨.inr ⟨_, verdict_outside, .refl⟩,
      List.forall_mem_singleton.mpr (end_calls (by region))⟩)
  have q2 := top.trans w2
  have q8 := (kept 8 (by decide)).trans w8
  have q9 := (kept 9 (by decide)).trans w9
  have q19 := (kept 19 (by decide)).trans w19
  have q20 := (kept 20 (by decide)).trans w20
  have q21 := (kept 21 (by decide)).trans w21
  have q22 := (kept 22 (by decide)).trans w22
  have q23 := (kept 23 (by decide)).trans w23
  replace regs : CleanupRegs r z := regs.after (by rv_keeps)
  clear w1 w2 w8 w9 w10 w11 w12 w13 w19 w20 w21 w22 w23 kept top invalid
  -- the strings on the stack of the function are returned
  have u2 := regs.u2
  have code4 := connectScripts_loaded (now.saved.code .connectBlock)
  rv_run code4
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 7116#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  have w8 : w 8 = a := by subst regs'; rv_fact
  have w9 : w 9 = 4096#64 := by subst regs'; rv_fact
  have w10 : w 10 = r 2 - 1624#64 := by subst regs'; rv_fact
  have w19 : w 19 = r 2 - 1656#64 := by subst regs'; rv_fact
  have w21 : w 21 = r 12 := by subst regs'; rv_fact
  have w22 : w 22 = r 2 - 456#64 := by subst regs'; rv_fact
  have w23 : w 23 = r 2 - 488#64 := by subst regs'; rv_fact
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w8 w9 w10 w19 w21 w22 w23 q2 q8 q9 q19 q20 q21 q22 q23
    subst regs'
    rv_keeps)
  clear regs' u2 q2 q8 q9 q19 q20 q21 q22 q23
  obtain ⟨u', v', _, _, texts⟩ := recorded.texts
  have codeB4 := codeB3.frozen still3
  have dispB := texts.dispose (w := w) (x := y) (cell := cell) (by simp) yat
    now.saved.host codeB4 tools.cover desk.stack desk.stackTaken desk.two desk.twoGap
    (by rw [w1]; decide) w2 w10
  refine leads_handed dispB now.saved.host.keep ?_
  rw [w1]
  rintro q4 out4 top kept - step4 still4
  replace recorded := recorded.pop (us := []) desk step4 (by simpa [xat] using desk.oneGap)
  have q2 := top.trans w2
  have q8 := (kept 8 (by decide)).trans w8
  have q9 := (kept 9 (by decide)).trans w9
  have q19 := (kept 19 (by decide)).trans w19
  have q21 := (kept 21 (by decide)).trans w21
  have q22 := (kept 22 (by decide)).trans w22
  have q23 := (kept 23 (by decide)).trans w23
  replace regs : CleanupRegs r q4 := regs.after (by rv_keeps)
  clear w1 w2 w8 w9 w10 w19 w21 w22 w23 kept top dispB
  have u2 := regs.u2
  have code5 := (connectScripts_loaded (now.saved.code .connectBlock)).frozen still4
  rv_run code5
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 7126#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  have w8 : w 8 = a := by subst regs'; rv_fact
  have w9 : w 9 = 4096#64 := by subst regs'; rv_fact
  have w10 : w 10 = r 2 - 1656#64 := by subst regs'; rv_fact
  have w21 : w 21 = r 12 := by subst regs'; rv_fact
  have w22 : w 22 = r 2 - 456#64 := by subst regs'; rv_fact
  have w23 : w 23 = r 2 - 488#64 := by subst regs'; rv_fact
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w8 w9 w10 w21 w22 w23 q2 q8 q9 q19 q21 q22 q23
    subst regs'
    rv_keeps)
  clear regs' u2 q2 q8 q9 q19 q21 q22 q23
  obtain ⟨u1, v1, _, _, texts⟩ := recorded.texts
  have codeB5 := codeB4.frozen still4
  have dispA := texts.dispose (w := w) (x := x) (cell := cell) (by simp) xat
    (now.saved.host.frozen still4) codeB5 tools.cover desk.stack desk.stackTaken desk.one
    desk.oneGap (by rw [w1]; decide) w2 w10
  refine leads_handed dispA now.saved.host.keep ?_
  rw [w1]
  rintro q6 out5 top kept - step5 still5
  replace recorded := recorded.pop (us := []) desk step5 (by simp)
  have q2 := top.trans w2
  have q8 := (kept 8 (by decide)).trans w8
  have q9 := (kept 9 (by decide)).trans w9
  have q21 := (kept 21 (by decide)).trans w21
  have q22 := (kept 22 (by decide)).trans w22
  have q23 := (kept 23 (by decide)).trans w23
  replace regs : CleanupRegs r q6 := regs.after (by rv_keeps)
  clear w1 w2 w8 w9 w10 w21 w22 w23 kept top dispA
  obtain ⟨fin, rejected⟩ := recorded.finish
  have same : Frozen p heap out5 ∧ True :=
    ⟨still1.trans still2 |>.trans still3 |>.trans still4 |>.trans still5, trivial⟩
  -- the line in the log
  have u2 := regs.u2
  have code6 := ((connectScripts_loaded (now.saved.code .connectBlock)).frozen still4).frozen
    still5
  have sofar : Frozen p out3 out5 ∧ True := ⟨still4.trans still5, trivial⟩
  clear still4 still5
  rv_run code6
  refine leads_pause (known := fun mid => Changes [(r 2 - 2496#64, 32)] out5 mid)
    (by region) ?_
  intro mid stores
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 7192#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  have w10 : w 10 = r 2 - 1592#64 := by subst regs'; rv_fact
  have w11 : w 11 = a + 57#64 := by subst regs'; rv_fact
  have w19 : w 19 = r 2 - 1592#64 := by subst regs'; rv_fact
  have w21 : w 21 = r 12 := by subst regs'; rv_fact
  have w22 : w 22 = r 2 - 456#64 := by subst regs'; rv_fact
  have w23 : w 23 = r 2 - 488#64 := by subst regs'; rv_fact
  have w9 : w 9 = 4096#64 := by subst regs'; rv_fact
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w9 w10 w11 w19 w21 w22 w23 q2 q8 q9 q21 q22 q23
    subst regs'
    rv_keeps)
  clear regs' u2 q2 q8 q9 q21 q22 q23
  have verdictGap := (site.gaps _ verdict_outside).1
  have off {q : Word × Nat} (part : Part q (connectStack r)) : Apart q (r 12, 72) :=
    verdictGap.symm.mono part
  have stateTaken : H.Owned heap (r 12) 72 :=
    start.memory.over.mine (r 12, 72) (.tail _ (List.mem_append_right _ verdict_outside))
  have low0 : Since H [] (rejectRanges r (r 2 - 1656#64) (r 2 - 1624#64)) 8 heap out5 :=
    fin.less (by decide)
  have owned {q : Word × Nat} (part : Part q (connectStack r)) : H.Owned out5 q.1 q.2 :=
    fin.owned (taken_part mine part)
  have stateNow : H.Owned out5 (r 12) 72 := fin.owned stateTaken
  have stored : Since H [] [(r 2 - 2496#64, 32)] 0 out5 mid := .changes stores
    (List.forall_mem_singleton.mpr (owned
      (show Part (r 2 - 2496#64, 32) (connectStack r) by region)))
  have stillS := changes_frozen (p := p) stores (List.forall_mem_singleton.mpr
    (show Span p.writable (r 2 - 2496#64) 32 by region))
  have texts2 : Texts p H [(r 2 - 2496#64, 32), (r 2 - 1592#64, 32), (r 2 - 1560#64, 32),
      (r 2 - 19504#64, 16384), (r 2 - 3120#64 - 4272#64, 4272), (r 2 - 3080#64, 8),
      (r 2 - 3120#64, 16)] 0 []
      out5 mid :=
    Texts.start (stored.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩))
  have low : w 2 - 16384#64 = r 2 - 19504#64 := by rw [w2, BitVec.sub_sub]; rfl
  have roomy : ∃ k, H.room out5 (k + 24) := (Texts.start low0).room (d := 32)
    ((start.memory.over.room all (k := 32) (by omega)).imp fun _ h => V.room_heap h) 24
    (by decide)
  have logPart : Part (r 2 - 19504#64, 16384) (connectStack r) := by region
  have maker := leads_maker (H := H) (r := w) (m := mid) .hash extra.maker
    (by rw [w1]; decide) (by rw [low]; region)
    ⟨by rw [w10]; region,
      by rw [w10]; exact stored.owned (owned
        (show Part (r 2 - 1592#64, 32) (connectStack r) by region)),
      by rw [low]; exact stored.owned (owned logPart),
      by rw [low, w10]; region,
      by change Shown p.readable 1 (w 11, 32); rw [w11]; exact hashShown,
      texts2.room (d := 24) roomy 4 (by decide)⟩
  refine leads_handed maker now.saved.host.keep ?_
  rw [w1, w10, low]
  rintro q7 out6 top kept - ⟨step6, hn, hbs, -, hstring, hnew⟩ still6
  replace texts2 := texts2.push (t := ⟨r 2 - 1592#64, hn, hbs⟩) step6
    (List.forall_mem_cons.mpr ⟨⟨_, .tail _ (.head _), .refl⟩,
      List.forall_mem_singleton.mpr ⟨_, .tail _ (.tail _ (.tail _ (.head _))), .refl⟩⟩)
    (by simp) hstring hnew
    (owned (show Part (r 2 - 1592#64, 32) (connectStack r) by region)) (by simp)
  have q2 := top.trans w2
  have q19 := (kept 19 (by decide)).trans w19
  have q21 := (kept 21 (by decide)).trans w21
  have q22 := (kept 22 (by decide)).trans w22
  have q23 := (kept 23 (by decide)).trans w23
  have q9 := (kept 9 (by decide)).trans w9
  replace regs : CleanupRegs r q7 := regs.after (by rv_keeps)
  clear w1 w2 w9 w10 w11 w19 w21 w22 w23 low kept top maker
  have rejected6 := rejected.since texts2.step stateNow (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨off (by region), off (by region), off (by region), off logPart, off belowPart,
      off (by region), off (by region)⟩)
  have u2 := regs.u2
  have code7 := (connectScripts_loaded (now.saved.code .connectBlock)).frozen
    (sofar.1 |>.trans stillS |>.trans still6)
  rv_run code7
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 7208#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  have w8 : w 8 = r 2 - 1560#64 := by subst regs'; rv_fact
  have w10 : w 10 = r 2 - 1560#64 := by subst regs'; rv_fact
  have w11 : w 11 = r 12 := by subst regs'; rv_fact
  have w19 : w 19 = r 2 - 1592#64 := by subst regs'; rv_fact
  have w22 : w 22 = r 2 - 456#64 := by subst regs'; rv_fact
  have w23 : w 23 = r 2 - 488#64 := by subst regs'; rv_fact
  have w9 : w 9 = 4096#64 := by subst regs'; rv_fact
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w8 w9 w10 w11 w19 w22 w23 q2 q9 q19 q21 q22 q23
    subst regs'
    rv_keeps)
  clear regs' u2 q2 q9 q19 q21 q22 q23
  have low : w 2 - 16384#64 = r 2 - 19504#64 := by rw [w2, BitVec.sub_sub]; rfl
  obtain ⟨n1, k1, bs1, cs1, one, two, -⟩ := rejected6.texts
  have object : Owned p.readable p.writable 8 (r 12, 72) := desk.state
  have printed := leads_stateString (r := w) (m := out6) extra.log (by rw [w1]; decide)
    (by rw [low]; region) (by rw [low]; exact texts2.step.owned (owned logPart))
    (texts2.room (d := 24) roomy 8 (by decide))
    ⟨by rw [w10]; region, by
        rw [w10]; exact texts2.step.owned (owned
          (show Part (r 2 - 1560#64, 32) (connectStack r) by region)),
      by rw [low, w10]; region, by rw [w11]; exact object.toShown,
      ⟨n1, bs1, by rw [w11]; exact one⟩, k1, cs1, by rw [w11]; exact two⟩
  refine leads_handed printed now.saved.host.keep ?_
  rw [w1, w10, low]
  rintro q8' out7 top kept - ⟨step7, sn, sbs, sstring, snew⟩ still7
  replace texts2 := texts2.push (t := ⟨r 2 - 1560#64, sn, sbs⟩) step7
    (List.forall_mem_cons.mpr ⟨⟨_, .tail _ (.tail _ (.head _)), .refl⟩,
      List.forall_mem_singleton.mpr ⟨_, .tail _ (.tail _ (.tail _ (.head _))), .refl⟩⟩)
    (fun t mem => by
      rw [List.mem_singleton] at mem
      subst mem
      change ∀ q ∈ [(r 2 - 1560#64, 32), (r 2 - 19504#64, 16384)],
        Apart q (r 2 - 1592#64, 32)
      exact List.forall_mem_cons.mpr ⟨by region, List.forall_mem_singleton.mpr (by region)⟩)
    sstring snew
    (owned (show Part (r 2 - 1560#64, 32) (connectStack r) by region))
    (fun t mem => by
      rw [List.mem_singleton] at mem
      subst mem
      change Apart (r 2 - 1560#64, 32) (r 2 - 1592#64, 32)
      region)
  have q2 := top.trans w2
  have q8 := (kept 8 (by decide)).trans w8
  have q19 := (kept 19 (by decide)).trans w19
  have q22 := (kept 22 (by decide)).trans w22
  have q23 := (kept 23 (by decide)).trans w23
  have q9 := (kept 9 (by decide)).trans w9
  replace regs : CleanupRegs r q8' := regs.after (by rv_keeps)
  clear w1 w2 w8 w9 w10 w11 w19 w22 w23 low kept top printed
  have u2 := regs.u2
  have code8 := (connectScripts_loaded (now.saved.code .connectBlock)).frozen
    (sofar.1 |>.trans stillS |>.trans still6 |>.trans still7)
  have mid7 : Frozen p out5 out7 ∧ True := ⟨stillS.trans still6 |>.trans still7, trivial⟩
  clear stillS still6 still7
  rv_run code8
  refine leads_pause (known := fun next => Changes [(r 2 - 3120#64, 16)] out7 next ∧
    readLE next (r 2 - 3120#64) 8 = r 2 - 1592#64 ∧
    readLE next (r 2 - 3112#64) 8 = r 2 - 1560#64)
    ⟨by region, by rv_fact, by rv_fact⟩ ?_
  rintro next ⟨stacked2, one2, two2⟩
  have stillA := changes_frozen (p := p) stacked2 (List.forall_mem_singleton.mpr
    (show Span p.writable (r 2 - 3120#64) 16 by region))
  have put : Since H [] [(r 2 - 3120#64, 16)] 0 out7 next := .changes stacked2
    (List.forall_mem_singleton.mpr (texts2.step.owned (owned
      (show Part (r 2 - 3120#64, 16) (connectStack r) by region))))
  replace texts2 := texts2.quiet put
    (List.forall_mem_singleton.mpr
      ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), .refl⟩)
    (fun t mem => List.forall_mem_singleton.mpr (by
      rcases List.mem_cons.mp mem with rfl | mem
      · change Apart (r 2 - 3120#64, 16) (r 2 - 1560#64, 32)
        region
      · rw [List.mem_singleton] at mem
        subst mem
        change Apart (r 2 - 3120#64, 16) (r 2 - 1592#64, 32)
        region))
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 7262#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  have w8 : w 8 = r 2 - 1560#64 := by subst regs'; rv_fact
  have w19 : w 19 = r 2 - 1592#64 := by subst regs'; rv_fact
  have w22 : w 22 = r 2 - 456#64 := by subst regs'; rv_fact
  have w23 : w 23 = r 2 - 488#64 := by subst regs'; rv_fact
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w8 w19 w22 w23 q2 q8 q19 q22 q23
    subst regs'
    rv_keeps)
  clear regs' u2 q2 q8 q19 q22 q23
  have low : w 2 - 16384#64 = r 2 - 19504#64 := by rw [w2, BitVec.sub_sub]; rfl
  have hashLive := texts2.live ⟨r 2 - 1592#64, hn, hbs⟩ (.tail _ (.head _))
  have stateLive := texts2.live ⟨r 2 - 1560#64, sn, sbs⟩ (.head _)
  have logged := leads_write (r := w) (m := next) .texts rfl extra.log (by rw [w1]; decide)
    (by rw [low]; region) (by rw [low]; exact texts2.step.owned (owned logPart))
    (texts2.room (d := 24) roomy 8 (by decide))
    ⟨by rw [w2]; region,
      by rw [w2, one2]; exact ⟨by region, hn, hbs, hashLive⟩,
      by
        rw [w2, show r 2 - 3120#64 + 8#64 = r 2 - 3112#64 by bv_decide, two2]
        exact ⟨by region, sn, sbs, stateLive⟩⟩
  refine leads_handed logged now.saved.host.keep ?_
  rw [w1, low]
  rintro q9' out8 top kept - step8 still8
  replace texts2 := texts2.quiet step8
    (List.forall_mem_singleton.mpr ⟨_, .tail _ (.tail _ (.tail _ (.head _))), .refl⟩)
    (fun t mem => List.forall_mem_singleton.mpr (by
      rcases List.mem_cons.mp mem with rfl | mem
      · change Apart (r 2 - 19504#64, 16384) (r 2 - 1560#64, 32)
        region
      · rw [List.mem_singleton] at mem
        subst mem
        change Apart (r 2 - 19504#64, 16384) (r 2 - 1592#64, 32)
        region))
  have q2 := top.trans w2
  have q8 := (kept 8 (by decide)).trans w8
  have q19 := (kept 19 (by decide)).trans w19
  have q22 := (kept 22 (by decide)).trans w22
  have q23 := (kept 23 (by decide)).trans w23
  replace regs : CleanupRegs r q9' := regs.after (by rv_keeps)
  clear w1 w2 w8 w19 w22 w23 low kept top logged hashLive stateLive
  -- the two printed strings are returned
  have u2 := regs.u2
  have code9 := (connectScripts_loaded (now.saved.code .connectBlock)).frozen
    (sofar.1 |>.trans mid7.1 |>.trans stillA |>.trans still8)
  rv_run code9
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 7272#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact q2
  have w10 : w 10 = r 2 - 1560#64 := by subst regs'; rv_fact
  have w19 : w 19 = r 2 - 1592#64 := by subst regs'; rv_fact
  have w22 : w 22 = r 2 - 456#64 := by subst regs'; rv_fact
  have w23 : w 23 = r 2 - 488#64 := by subst regs'; rv_fact
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w10 w19 w22 w23 q2 q8 q19 q22 q23
    subst regs'
    rv_keeps)
  clear regs' u2 q2 q8 q19 q22 q23
  have later : Frozen p out5 out8 := mid7.1.trans stillA |>.trans still8
  have belowTaken : H.Owned out5 (r 2 - 3120#64 - 4272#64) 4272 := owned belowPart
  have dispS := texts2.dispose (w := w) (sp := r 2 - 3120#64) (cell := cell)
    (x := ⟨r 2 - 1560#64, sn, sbs⟩) (.head _) rfl
    (now.saved.host.frozen (sofar.1 |>.trans later))
    (text.frozen (start.memory.over.same.trans (same.1.trans later))) tools.cover desk.stack
    belowTaken
    (show Owned p.readable p.writable 8 (r 2 - 1560#64, 32) by region)
    (show Apart (r 2 - 3120#64 - 4272#64, 4272) (r 2 - 1560#64, 32) by region)
    (by rw [w1]; decide) w2 w10
  refine leads_handed dispS now.saved.host.keep ?_
  rw [w1]
  rintro q10' out9 top kept - step9 still9
  replace texts2 := texts2.pop (us := []) step9
    (List.forall_mem_singleton.mpr ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))),
      .refl⟩)
    (fun t mem => List.forall_mem_singleton.mpr (by
      rw [List.nil_append, List.mem_singleton] at mem
      subst mem
      change Apart (r 2 - 3120#64 - 4272#64, 4272) (r 2 - 1592#64, 32)
      region))
  have q2 := top.trans w2
  have q19 := (kept 19 (by decide)).trans w19
  have q22 := (kept 22 (by decide)).trans w22
  have q23 := (kept 23 (by decide)).trans w23
  replace regs : CleanupRegs r q10' := regs.after (by rv_keeps)
  clear w1 w2 w10 w19 w22 w23 kept top dispS
  have u2 := regs.u2
  have code10 := (connectScripts_loaded (now.saved.code .connectBlock)).frozen
    (sofar.1 |>.trans later |>.trans still9)
  rv_run code10
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 7282#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact q2
  have w10 : w 10 = r 2 - 1592#64 := by subst regs'; rv_fact
  have w22 : w 22 = r 2 - 456#64 := by subst regs'; rv_fact
  have w23 : w 23 = r 2 - 488#64 := by subst regs'; rv_fact
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w10 w22 w23 q2 q19 q22 q23
    subst regs'
    rv_keeps)
  clear regs' u2 q2 q19 q22 q23
  have dispH := texts2.dispose (w := w) (sp := r 2 - 3120#64) (cell := cell)
    (x := ⟨r 2 - 1592#64, hn, hbs⟩) (.head _) rfl
    (now.saved.host.frozen (sofar.1 |>.trans later |>.trans still9))
    (text.frozen (start.memory.over.same.trans (same.1.trans later |>.trans still9))) tools.cover
    desk.stack belowTaken
    (show Owned p.readable p.writable 8 (r 2 - 1592#64, 32) by region)
    (show Apart (r 2 - 3120#64 - 4272#64, 4272) (r 2 - 1592#64, 32) by region)
    (by rw [w1]; decide) w2 w10
  refine leads_handed dispH now.saved.host.keep ?_
  rw [w1]
  rintro q11 out10 top kept - step10 still10
  replace texts2 := texts2.pop (us := []) (vs := []) step10
    (List.forall_mem_singleton.mpr ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))),
      .refl⟩) (by simp)
  have q2 := top.trans w2
  have q22 := (kept 22 (by decide)).trans w22
  have q23 := (kept 23 (by decide)).trans w23
  replace regs : CleanupRegs r q11 := regs.after (by rv_keeps)
  clear w1 w2 w10 w22 w23 kept top dispH
  -- the whole path up to here as one step
  let T := rejectRanges r (r 2 - 1656#64) (r 2 - 1624#64) ++
    [(r 2 - 2496#64, 32), (r 2 - 1592#64, 32), (r 2 - 1560#64, 32), (r 2 - 19504#64, 16384),
      (r 2 - 3120#64 - 4272#64, 4272), (r 2 - 3080#64, 8), (r 2 - 3120#64, 16)]
  have whole : Since H [] T (8 + _) heap out10 :=
    (fin.parts (T := T) fun q mem => ⟨q, List.mem_append_left _ mem, .refl⟩).less (by decide)
      |>.trans (texts2.step.parts (T := T) fun q mem => ⟨q, List.mem_append_right _ mem, .refl⟩)
        (by simp) (fun q mem => .inl ⟨q, mem, .refl⟩)
  have unchanged : Frozen p heap out10 ∧ True :=
    ⟨same.1.trans later |>.trans still9 |>.trans still10, trivial⟩
  have places : ∀ q ∈ T, EndPlace r n q := by
    refine List.forall_mem_append.mpr ⟨connectDesk_places (by region) (by region), ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨.inl (scratch_locals (by region)), .inl (scratch_objects (by region)),
      .inl (scratch_objects (by region)), end_calls (by region), end_calls (by region),
      .inl ⟨_, .tail _ (.head _), show Part (r 2 - 3080#64, 8) (r 2 - 3088#64, 16) by region⟩,
      end_calls (by region)⟩
  have done := start.beside whole unchanged.1 places
  have rejectedNow := rejected.since texts2.step stateNow (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨off (by region), off (by region), off (by region), off logPart, off belowPart,
      off (by region), off (by region)⟩)
  have apartAll (z : Word × Nat) (inside : Part z (connectStack r))
      (part : Part z (r 2 - 2152#64, 16) ∨ Part z (r 2 - 488#64, 64)) :
      ∀ q ∈ T, Apart q z := by
    have gap (q : Word × Nat) (one : Apart q (r 2 - 2152#64, 16))
        (two : Apart q (r 2 - 488#64, 64)) : Apart q z :=
      part.elim one.mono_right two.mono_right
    refine List.forall_mem_append.mpr ⟨?_, ?_⟩
    · simp only [rejectRanges, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true]
      exact ⟨gap _ (by region) (by region), gap _ (by region) (by region),
        gap _ (by region) (by region), (off inside).symm, gap _ (by region) (by region)⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨gap _ (by region) (by region), gap _ (by region) (by region),
        gap _ (by region) (by region), gap _ (by region) (by region),
        gap _ (by region) (by region), gap _ (by region) (by region),
        gap _ (by region) (by region)⟩
  have reasonPart' : Part (r 2 - 488#64, 32) (r 2 - 488#64, 64) := by region
  have messagePart' : Part (r 2 - 456#64, 32) (r 2 - 488#64, 64) := by region
  have reasonLast : StringAt p H (r 2 - 488#64) nr bs out10 := reason.since whole
    (taken_part mine reasonPart) (apartAll _ reasonPart (.inr reasonPart'))
  have messageLast : StringAt p H (r 2 - 456#64) nm cs out10 := message.since whole
    (taken_part mine messagePart) (apartAll _ messagePart (.inr messagePart'))
  have vectorAt (x : Word) : x - 2152#64 + 8#64 = x - 2144#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg x]
    rfl
  have vectorOne : Part (r 2 - 2152#64, 8) (connectStack r) := by
    show Part (r 2 - 2152#64, 8) (connectStack r)
    region
  have vectorTwo : Part (r 2 - 2144#64, 8) (connectStack r) := by
    show Part (r 2 - 2144#64, 8) (connectStack r)
    region
  replace none1 : readLE out10 (r 2 - 2152#64) 8 = 0#64 :=
    (read_copied (whole.copy (taken_part mine vectorOne)
      (apartAll _ vectorOne (.inl (by region))))).trans none1
  replace none2 : readLE out10 (r 2 - 2144#64) 8 = 0#64 :=
    (read_copied (whole.copy (taken_part mine vectorTwo)
      (apartAll _ vectorTwo (.inl (by region))))).trans none2
  have slotPart : Part (r 2 - 3080#64, 8) (connectStack r) := by region
  have belowScratch : Part (r 2 - 3120#64 - 4128#64, 4128) (r 2 - 1051696#64, 1048592) := by
    region
  have belowStack : Part (r 2 - 3120#64 - 4128#64, 4128) (connectStack r) := by region
  have stacked3 : connectStack r ∈
      o.ranges ++ connectStack r :: (K.ranges ++ connectOutside r n) :=
    List.mem_append_right _ (.head _)
  have cells : (r 12, 72) ∈ o.ranges ++ connectStack r :: (K.ranges ++ connectOutside r n) :=
    List.mem_append_right _ (.tail _ (List.mem_append_right _ verdict_outside))
  have threads := messageLast.used
  have others := reasonLast.used
  have freedOne (g : Word × Nat) (mem : g ∈ cs) := foreign g (List.mem_append_right _ mem)
  have freedTwo (g : Word × Nat) (mem : g ∈ bs) := foreign g (List.mem_append_left _ mem)
  -- the two strings of the state of the transaction are returned
  have u2 := regs.u2
  have code11 := (connectScripts_loaded (now.saved.code .connectBlock)).frozen
    (sofar.1 |>.trans later |>.trans still9 |>.trans still10)
  rv_run code11
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 7292#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact q2
  have w10 : w 10 = r 2 - 456#64 := by subst regs'; rv_fact
  have w23 : w 23 = r 2 - 488#64 := by subst regs'; rv_fact
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w10 w23 q2 q22 q23
    subst regs'
    rv_keeps)
  clear regs' u2 q2 q22 q23
  have mine10 : H.Owned out10 (connectStack r).1 (connectStack r).2 :=
    done.memory.over.mine _ (.head _)
  have code12 := text.frozen done.memory.over.same
  have first := leads_dispose (r := w) (n := nm) (bs := cs) done.saved.host code12 tools.cover
    (by rw [w1]; decide) (by rw [w2]; region) (by rw [w10]; region)
    (by rw [w2]; exact taken_part mine10 belowStack) (by rw [w2, w10]; region)
    (by rw [w10]; exact messageLast)
  refine leads_handed first done.saved.host.keep ?_
  rw [w1]
  rintro q12 out11 top kept - step11 still11
  rw [w2] at step11
  have two1 : StringAt p H (r 2 - 488#64) nr bs out11 := by
    refine reasonLast.past step11 (taken_part mine10
      (show Part (r 2 - 488#64, 32) (connectStack r) from reasonPart))
      (List.forall_mem_singleton.mpr (by region))
      (fun g mem => (freedOne g mem _ (List.mem_append_right _ stacked3)).mono_right reasonPart)
      fun q mem g inside eq => ?_
    refine (cross g inside q mem) q.1 ?_ ?_
    · rw [eq, Hits, BitVec.sub_self]
      exact (threads g inside).1
    · rw [Hits, BitVec.sub_self]
      exact (others q mem).1
  have markOwn : H.Owned out10 (r 12) 72 :=
    done.memory.over.mine (r 12, 72) (.tail _ (List.mem_append_right _ verdict_outside))
  have rejected11 := rejectedNow.after step11 markOwn
    (List.forall_mem_append.mpr
      ⟨fun g mem => freedOne g mem _ (List.mem_append_right _ cells),
      List.forall_mem_singleton.mpr (off belowStack)⟩)
    (fun g mem => ⟨(threads g mem).1,
      (live g (List.mem_append_right _ mem)).2⟩)
  have done11 := done.discard step11 still11
    (fun y own gap => outside_iff.mpr fun g mem =>
      made g (List.mem_append_right _ mem) y own gap)
    freedOne (fun g mem => (threads g mem).1) (List.forall_mem_singleton.mpr belowScratch)
  replace none1 : readLE out11 (r 2 - 2152#64) 8 = 0#64 :=
    (read_copied (step11.kept (taken_part mine10 vectorOne)
      (fun g mem => (freedOne g mem _ (List.mem_append_right _ stacked3)).mono_right vectorOne)
      (List.forall_mem_singleton.mpr (by region)))).trans none1
  replace none2 : readLE out11 (r 2 - 2144#64) 8 = 0#64 :=
    (read_copied (step11.kept (taken_part mine10 vectorTwo)
      (fun g mem => (freedOne g mem _ (List.mem_append_right _ stacked3)).mono_right vectorTwo)
      (List.forall_mem_singleton.mpr (by region)))).trans none2
  have q2 := top.trans w2
  have q23 := (kept 23 (by decide)).trans w23
  replace regs : CleanupRegs r q12 := regs.after (by rv_keeps)
  clear w1 w2 w10 w23 kept top first
  have u2 := regs.u2
  have code13 := (connectScripts_loaded (done11.saved.code .connectBlock))
  rv_run code13
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 7302#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact q2
  have w10 : w 10 = r 2 - 488#64 := by subst regs'; rv_fact
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w10 q2 q23
    subst regs'
    rv_keeps)
  clear regs' u2 q2 q23
  have mine11 : H.Owned out11 (connectStack r).1 (connectStack r).2 :=
    done11.memory.over.mine _ (.head _)
  have second := leads_dispose (r := w) (n := nr) (bs := bs) done11.saved.host
    (text.frozen done11.memory.over.same) tools.cover
    (by rw [w1]; decide) (by rw [w2]; region) (by rw [w10]; region)
    (by rw [w2]; exact taken_part mine11 belowStack) (by rw [w2, w10]; region)
    (by rw [w10]; exact two1)
  refine leads_handed second done11.saved.host.keep ?_
  rw [w1]
  rintro q13 out12 top kept - step12 still12
  rw [w2] at step12
  have rejected12 := rejected11.after step12
    (done11.memory.over.mine (r 12, 72) (.tail _ (List.mem_append_right _ verdict_outside)))
    (List.forall_mem_append.mpr
      ⟨fun g mem => freedTwo g mem _ (List.mem_append_right _ cells),
      List.forall_mem_singleton.mpr (off belowStack)⟩)
    (fun g mem => ⟨(others g mem).1, (live g (List.mem_append_left _ mem)).2⟩)
  have done12 := done11.discard step12 still12
    (fun y own gap => outside_iff.mpr fun g mem =>
      made g (List.mem_append_left _ mem) y own gap)
    freedTwo (fun g mem => (others g mem).1) (List.forall_mem_singleton.mpr belowScratch)
  replace none1 : readLE out12 (r 2 - 2152#64) 8 = 0#64 :=
    (read_copied (step12.kept (taken_part mine11 vectorOne)
      (fun g mem => (freedTwo g mem _ (List.mem_append_right _ stacked3)).mono_right vectorOne)
      (List.forall_mem_singleton.mpr (by region)))).trans none1
  replace none2 : readLE out12 (r 2 - 2144#64) 8 = 0#64 :=
    (read_copied (step12.kept (taken_part mine11 vectorTwo)
      (fun g mem => (freedTwo g mem _ (List.mem_append_right _ stacked3)).mono_right vectorTwo)
      (List.forall_mem_singleton.mpr (by region)))).trans none2
  have q2 := top.trans w2
  replace regs : CleanupRegs r q13 := regs.after (by rv_keeps)
  clear w1 w2 w10 kept top second
  -- the vector of checks is destroyed
  have u2 := regs.u2
  have code14 := (connectScripts_loaded (done12.saved.code .connectBlock))
  rv_run code14
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 7308#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact q2
  have w10 : w 10 = r 2 - 2152#64 := by subst regs'; rv_fact
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w10 q2
    subst regs'
    rv_keeps)
  clear regs' u2 q2
  have mine12 : H.Owned out12 (connectStack r).1 (connectStack r).2 :=
    done12.memory.over.mine _ (.head _)
  have framePart : Part (r 2 - 3120#64 - 64#64, 64) (connectStack r) := by region
  have dropped := leads_checksDrop (r := w) (H := H) done12.saved.host
    (extra.checksDrop.frozen done12.memory.over.same) (by rw [w1]; decide)
    (by rw [w2]; region) (by rw [w2]; exact taken_part mine12 framePart)
    (by rw [w10]; region) (by rw [w10]; exact none1)
    (by rw [w10, show r 2 - 2152#64 + 8#64 = r 2 - 2144#64 from vectorAt _]; exact none2)
    (by rw [w2, w10]; region)
  refine leads_handed dropped done12.saved.host.keep ?_
  rw [w1]
  rintro q14 out13 top kept - step13 still13
  rw [w2] at step13
  have done13 := done12.beside step13 still13
    (List.forall_mem_singleton.mpr (end_calls (by region)))
  have rejected13 := rejected12.since step13
    (done12.memory.over.mine (r 12, 72) (.tail _ (List.mem_append_right _ verdict_outside)))
    (List.forall_mem_singleton.mpr (off framePart))
  have q2 := top.trans w2
  replace regs : CleanupRegs r q14 := regs.after (by rv_keeps)
  clear w1 w2 w10 kept top dropped
  have u2 := regs.u2
  have code15 := (connectScripts_loaded (done13.saved.code .connectBlock))
  rv_run code15
  refine leads_pause (known := fun last => Changes [(r 2 - 3080#64, 8)] out13 last ∧
    readLE last (r 2 - 3080#64) 8 = 0#64) ⟨by region, by rv_fact⟩ ?_
  rintro last ⟨zeroed, value⟩
  have stillZ := changes_frozen (p := p) zeroed (List.forall_mem_singleton.mpr
    (show Span p.writable (r 2 - 3080#64) 8 by region))
  have lastStep : Since H [] [(r 2 - 3080#64, 8)] 0 out13 last := .changes zeroed
    (List.forall_mem_singleton.mpr (taken_part (done13.memory.over.mine _ (.head _)) slotPart))
  have done14 := done13.beside lastStep stillZ (List.forall_mem_singleton.mpr
    (.inl ⟨_, .tail _ (.head _), show Part (r 2 - 3080#64, 8) (r 2 - 3088#64, 16) by region⟩))
  have rejected14 := rejected13.since lastStep
    (done13.memory.over.mine (r 12, 72) (.tail _ (List.mem_append_right _ verdict_outside)))
    (List.forall_mem_singleton.mpr (off slotPart))
  exact rejectEnd tools (regs.after (by rv_keeps)) done14 value rejected14 start.memory.mine
    start.memory.over.mine (by omega)


end BtcLean.Impl.ISA.RV64.Chain
