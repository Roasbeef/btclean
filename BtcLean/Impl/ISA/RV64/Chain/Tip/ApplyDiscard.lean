import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyShell
import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyWrite
import BtcLean.Impl.ISA.RV64.Chain.StringDispose

/-!
  # The end of the work on a rejected block in Core's `ConnectTip` on RV64

  Checked claims:
  * `leads_applyDiscard`: the program returns the strings of the block and the verdict, and the
    memory of the coin view.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e a b t mode code : Word}
  {c k z n s ln lr : Nat} {m0 m mid : Memory} {r u : Nat → Word} {i : Stage} {V W Z : ChainView}
  {R ts us nbs rbs bs rest : List (Word × Nat)} {f : TipPhase} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program calls `_M_dispose` for a string on its stack. -/
private theorem leads_applyDispose
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i mode code us f Z (bs ++ rest) n mid)
    (later : Later p m0 mid) (u2 : u 2 = r 2 - 1760#64) (u10 : u 10 = a)
    (link : (u 1).toNat % 2 = 0) (object : Shown p.readable 8 (a, 32))
    (gap : Apart (r 2 - 5888#64, 4128) (a, 32)) (text : StringAt p H a s bs mid)
    (next : ∀ q heap, q 2 = r 2 - 1760#64 → Keeps saved q u →
      ApplyState p lib H C K T cell r m V R ts i mode code us f Z rest n heap →
      RangesKept H rest mid heap → Later p m0 heap → Leads p lib ⟨u 1, q, heap⟩ post) :
    Leads p lib ⟨coreRV64StringDisposeBase, u, mid⟩ post := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨⟨host, _⟩, _⟩ := state.base entry.ready.later
  have top : u 2 - 4128#64 = r 2 - 5888#64 := by
    rw [u2, BitVec.sub_sub]
    rfl
  have below : Part (r 2 - 5888#64, 4128) (applyDeep r) := by region
  subst u10
  refine leads_handed (leads_dispose (n := s) (bs := bs) host (entry.text.frozen later)
    entry.cover.heaps link (by rw [top]; region) object
      (by rw [top]; exact used_part state.deep below) (by rw [top]; exact gap) text)
    host.keep fun q heap q2 saves _ step same => ?_
  rw [top] at step
  obtain ⟨state, still⟩ := state.dispose step (fun q mem => (text.used q mem).1) same
    (List.forall_mem_singleton.mpr below)
  exact next q heap (q2.trans u2) saves state still (state.base entry.ready.later).2

set_option maxRecDepth 65536 in
/-- The program returns the strings of the block and the verdict and the memory of the coin
view. -/
theorem leads_applyDiscard
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i 1#64 code us
      ⟨V.active, applyLayer r none, applyHeld e b t, []⟩ W (failOwn r nbs rbs) n mid)
    (later : Later p m0 mid) (regs : FailRegs r t cell u)
    (u9 : u 9 = r 2 - 1296#64) (u20 : u 20 = r 2 - 1264#64)
    (name : StringAt p H (r 2 - 1296#64) ln nbs mid)
    (text : StringAt p H (r 2 - 1264#64) lr rbs mid) (enough : n + c ≤ applyRoom c z)
    (next : ∀ q heap, FailRegs r t cell q →
      ApplyState p lib H C K T cell r m V R ts i 1#64 code us
        ⟨V.active, none, applyHeld e b t, []⟩ W (applyParts r) (n + c) heap → Later p m0 heap →
          Leads p lib ⟨coreRV64ConnectTipBase + 1080#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 950#64, u, mid⟩ post := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨u2, u18, u25, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code' 960
  replace state := state.perm
    (as := rbs ++ ((applyName r :: nbs) ++ applyReason r :: failRest r)) (by fail_perm)
  refine leads_applyDispose (a := r 2 - 1264#64) (s := lr) (bs := rbs)
    (rest := (applyName r :: nbs) ++ applyReason r :: failRest r) entry state later (by rv_fact)
      (by rv_fact) (by simp only [↓readPut]; decide) (by region) (by region) text
        fun q heap q2 saves state still later => ?_
  replace name : StringAt p H (r 2 - 1296#64) ln nbs heap :=
    name.settled (still.copies (r 2 - 1296#64, 32) (by simp))
      fun a j pos nonzero mem => still.blocks a j pos nonzero (by simp [mem])
  change Leads p lib ⟨coreRV64ConnectTipBase + 960#64, q, heap⟩ post
  have q9 : q 9 = r 2 - 1296#64 := by rv_fact
  have regs : FailRegs r t cell q := ⟨q2, by rv_fact, by rv_fact, by rv_keeps⟩
  have ⟨_, u18, u25, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code' 970
  replace state := state.perm
    (as := nbs ++ (applyName r :: applyReason r :: failRest r)) (by fail_perm)
  refine leads_applyDispose (a := r 2 - 1296#64) (s := ln) (bs := nbs)
    (rest := applyName r :: applyReason r :: failRest r) entry state later (by rv_fact)
      (by rv_fact) (by simp only [↓readPut]; decide) (by region) (by region) name
        fun q' heap' q2' saves' state _ later => ?_
  change Leads p lib ⟨coreRV64ConnectTipBase + 970#64, q', heap'⟩ post
  have regs' : FailRegs r t cell q' := ⟨q2', by rv_fact, by rv_fact, by rv_keeps⟩
  have ⟨_, u18', u25', kept'⟩ := regs'
  replace state := state.perm (as := applyRest r) (by fail_perm)
  have code' := (entry.act.frozen later) .connectTip
  have face : readLE heap' (r 2 - 576#64) 8 = 13519552#64 :=
    have ⟨⟨_, _, _, run⟩, _⟩ := state
    entry.calls.face (l := ⟨r 2 - 576#64, none⟩) run.run.node rfl
  have table := entry.table.1.shown
  have word := (entry.table.1.first later 8 (Nat.le_refl 8)).trans entry.table.2
  rv_run code'
  rw [store_same (by rv_fact)]
  refine leads_applyCall entry (ret := coreRV64ConnectTipBase + 992#64) (X := [])
    (rest := applyRest r) state (.refl _) (by rv_fact) (by rv_fact; rfl) (by decide) (by omega)
      (fun _ _ _ ready => entry.calls.empties (l := ⟨r 2 - 576#64, none⟩) ready
        rfl (by rv_fact)) (fun _ _ _ _ ⟨_, cs, same, shell⟩ => same ▸ shell.apart)
          fun f' q E heap q2 saves out state _ _ later => ?_
  obtain ⟨phase, cs, same, shell⟩ := out
  rw [phase, same] at state
  have regs : FailRegs r t cell q := ⟨q2, by rv_fact, by rv_fact, by rv_keeps⟩
  have ⟨u2, u18, u25, kept⟩ := regs
  refine leads_applyShell (o := 8) (start := coreRV64ConnectTipBase + 992#64)
    (chunks := coreRV64ConnectTipBase + 1036#64) (rest := coreRV64ConnectTipBase + 1054#64)
    (nodes := coreRV64ConnectTipBase + 1062#64) entry
      (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) state u2 shell fun q' heap' keeps state => ?_
  have saves' := keeps.1
  exact next q' heap' ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ state
    (state.base entry.ready.later).2

end BtcLean.Impl.ISA.RV64.Chain
