import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectState
import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectTools
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunState

/-!
# `ConnectBlock` rejects a block where a transaction is not final for its relative locks

The check is in the loop, while the state object of the transaction is in scope. The function writes
a line into the log, records the rejection `bad-txns-nonfinal`, returns the strings of the
object and leaves.

Checked claims:

* `rejectLocks`: the call returns false, and the state has the code `BLOCK_CONSENSUS`.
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
  {F F' : List (Word × Nat)} {coins : UtxoSet} {i cost fees spent len total : Nat}
  {m heap : Memory} {o : RunOwn} {site : ConnectSite B K r pow s b e rest n c t F m}

set_option maxRecDepth 131072 in
/-- The function rejects a block with a transaction that is not final for its relative locks. -/
theorem rejectLocks (tools : EarlyTools B lib m) (extra : RejectTools p lib H m)
    (text : Linked p CoreBlockRV64.image m) (regs : CleanupRegs r u)
    (empty : EmptyState p H (txState r) heap)
    (now : EndOpen site lib cell none coins spent F' o len heap)
    (ready : BlockReady p H pow b (r 11) (r 12) c heap)
    (all : ∃ k, V.room (r 14) m (k + total)) (few : spent + rejectRoom ≤ total) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 7698#64, u, heap⟩ (BlockRejected site total 1#64) := by
  have stack := site.stack
  unfold rejectRoom at few
  have u2 := regs.u2
  have code' := connectLocks_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine leads_pause (known := fun mid => Changes [(r 2 - 2560#64, 32)] heap mid)
    (by region) ?_
  intro mid stores
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 7790#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  replace regs : CleanupRegs r w := regs.after (by
    subst regs'
    clear u2
    rv_keeps)
  have w22 : w 22 = r 2 - 456#64 := by subst regs'; rv_fact
  have w23 : w 23 = r 2 - 488#64 := by subst regs'; rv_fact
  clear regs' u2
  have still := changes_frozen (p := p) stores (by simpa using by region)
  obtain ⟨now, ready⟩ := now.fresh ready stores still
    (List.forall_mem_singleton.mpr (.inl (scratch_locals (by region))))
  have object : Part (txState r, 72) (connectStack r) := by
    unfold txState
    region
  have objectTaken : H.Owned mid (txState r) 72 :=
    taken_part (now.memory.over.mine _ (.head _)) object
  replace empty := empty.copied (changes_copy stores (show ∀ z ∈ [(r 2 - 2560#64, 32)],
    Apart z (txState r, 72) by
      unfold txState
      exact List.forall_mem_singleton.mpr (by region))) objectTaken
  have low : w 2 - 16384#64 = r 2 - 19504#64 := by rw [w2, BitVec.sub_sub]; rfl
  have roomy : ∃ k, H.room mid (k + 8) := (now.memory.over.room all (k := 8) (by omega)).imp
    fun _ h => V.room_heap h
  have logTaken : H.Owned mid (r 2 - 19504#64) 16384 := taken_part
    (now.memory.over.mine _ (.head _))
    (show Part (r 2 - 19504#64, 16384) (connectStack r) by region)
  have call := leads_write (r := w) (m := mid) .name rfl extra.log (by rw [w1]; decide)
    (by rw [low]; region) (by rw [low]; exact logTaken) roomy trivial
  refine leads_handed call now.saved.host.keep ?_
  rw [w1, low]
  rintro q out2 top kept - step still2
  have fresh := ready.state.since step (List.forall_mem_singleton.mpr
    ((site.gaps _ verdict_outside).1.symm.mono
      (show Part (r 2 - 19504#64, 16384) (connectStack r) by region)))
  replace now := now.beside step still2 (List.forall_mem_singleton.mpr (end_calls (by region)))
  have q22 := (kept 22 (by decide)).trans w22
  have q23 := (kept 23 (by decide)).trans w23
  replace empty := empty.copied (step.copy objectTaken
    (show ∀ z ∈ [(r 2 - 19504#64, 16384)], Apart z (txState r, 72) by
      unfold txState
      exact List.forall_mem_singleton.mpr (by region))) (step.owned objectTaken)
  have q2 := top.trans w2
  replace regs : CleanupRegs r q := regs.after (by rv_keeps)
  clear w22 w23 objectTaken call w1 low kept top step stores still still2 roomy ready w2
  have u2 := regs.u2
  have code' := connectLocks_loaded (now.saved.code .connectBlock)
  rv_run code'
  have desk := connectDesk (a := r 2 - 1784#64) (b := r 2 - 1752#64) site now.memory.over
    (by region) (by region)
    (by region) (by region) (by region) fresh.object
  have base : ∃ k, H.room out2 (k + 24) :=
    (now.memory.over.room all (k := 24) (by omega)).imp fun _ h => V.room_heap h
  have strings : Texts p H (rejectRanges r (r 2 - 1784#64) (r 2 - 1752#64)) 0 [] out2 out2 :=
    Texts.start (.refl ..)
  have start := now
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 7808#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  have w10 : w 10 = r 2 - 1784#64 := by
    subst regs'
    change r 2 + 18446744073709549832#64 = r 2 - 1784#64
    bv_decide
  have w11 : w 11 = 0x93b080#64 := by subst regs'; rfl
  have w8 : w 8 = r 2 - 1784#64 := by
    subst regs'
    change r 2 + 18446744073709549832#64 = r 2 - 1784#64
    bv_decide
  have w22 : w 22 = r 2 - 456#64 := by subst regs'; exact q22
  have w23 : w 23 = r 2 - 488#64 := by subst regs'; exact q23
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w8 w10 w11 w22 w23
    subst regs'
    rv_keeps)
  clear regs' u2 q2
  have code' := text.frozen now.memory.over.same
  have call := desk.reason (w := w) (n := 17) strings now.saved.host code' tools.cover
    tools.check.texts
    ((extra.texts.frozen now.memory.over.same).text 448 17 (by decide) (b := 0x93b080#64)
      rfl (by decide) (by decide))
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
  have q22 := (kept 22 (by decide)).trans w22
  have q23 := (kept 23 (by decide)).trans w23
  replace regs : CleanupRegs r q := regs.after (by rv_keeps)
  have code3 := connectLocks_loaded (now.saved.code .connectBlock)
  have u2 := regs.u2
  rv_run code3
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 7826#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact q2
  have w8 : w 8 = r 2 - 1784#64 := by subst regs'; exact q8
  have w10 : w 10 = r 2 - 1752#64 := by
    subst regs'
    change r 2 + 18446744073709549864#64 = r 2 - 1752#64
    bv_decide
  have w11 : w 11 = 0xae12e8#64 := by subst regs'; rfl
  have w18 : w 18 = r 2 - 1752#64 := by
    subst regs'
    change r 2 + 18446744073709549864#64 = r 2 - 1752#64
    bv_decide
  have w22 : w 22 = r 2 - 456#64 := by subst regs'; exact q22
  have w23 : w 23 = r 2 - 488#64 := by subst regs'; exact q23
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w8 w10 w11 w18 w22 w23 q2 q8 q22 q23
    subst regs'
    rv_keeps)
  clear regs' u2 q2 q8 q22 q23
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
  have v18 := (kept2 18 (by decide)).trans w18
  have v22 := (kept2 22 (by decide)).trans w22
  have v23 := (kept2 23 (by decide)).trans w23
  replace regs : CleanupRegs r v := regs.after (by rv_keeps)
  have code5 := code3.frozen still4
  have u2 := regs.u2
  rv_run code5
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 7838#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact v2
  have w8 : w 8 = r 2 - 1784#64 := by subst regs'; exact v8
  have w18 : w 18 = r 2 - 1752#64 := by subst regs'; exact v18
  have w10 : w 10 = r 12 := by
    subst regs'
    change readLE out4 (r 2 + 18446744073709548568#64) 8 = r 12
    rw [show r 2 + 18446744073709548568#64 = r 2 - 3048#64 by bv_decide]
    exact now.saved.state
  have w11 : w 11 = 1#64 := by subst regs'; rfl
  have w12 : w 12 = r 2 - 1784#64 := by
    subst regs'
    change r 2 + 18446744073709549832#64 = r 2 - 1784#64
    bv_decide
  have w13 : w 13 = r 2 - 1752#64 := by
    subst regs'
    change r 2 + 18446744073709549864#64 = r 2 - 1752#64
    bv_decide
  have w22 : w 22 = r 2 - 456#64 := by subst regs'; exact v22
  have w23 : w 23 = r 2 - 488#64 := by subst regs'; exact v23
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w8 w10 w11 w12 w13 w18 w22 w23 v2 v8 v18 v22 v23
    subst regs'
    rv_keeps)
  clear regs' u2 v2 v8 v18 v22 v23
  have code6 := code'.frozen still3 |>.frozen still4
  have call3 := desk.invalid .block (w := w) strings xat yat (by rw [xsize, ysize]; decide) fresh
    now.saved.host code6 tools.cover (Texts.room strings base 2 (by decide))
    (by rw [w1]; decide) w2 w10 w11 w12 w13 (by decide)
  refine leads_handed call3 now.saved.host.keep ?_
  rw [w1]
  rintro z out5 top3 kept3 - ⟨z10, ⟨step3, short⟩, recorded⟩ still5
  have z2 := top3.trans w2
  have z8 := (kept3 8 (by decide)).trans w8
  have z18 := (kept3 18 (by decide)).trans w18
  have z22 := (kept3 22 (by decide)).trans w22
  have z23 := (kept3 23 (by decide)).trans w23
  replace regs : CleanupRegs r z := regs.after (by rv_keeps)
  have same : Frozen p out2 out5 := still3.trans still4 |>.trans still5
  have code7 := connectLocks_loaded (now.saved.code .connectBlock)
  have code8 := code7.frozen still5
  rv_run code8
  exact rejectEmpty tools text start desk (by region) (by region) empty (regs.after (by rv_keeps))
    z8 z18 z10 z22 z23 xat yat recorded same (by omega)

end BtcLean.Impl.ISA.RV64.Chain
