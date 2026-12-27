import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectEnd
import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectParts

/-!
# A rejection in the loop leaves `ConnectBlock` like a coinbase that pays too much

The rejections after `Invalid` share their code. The function stores the result, returns the two
strings on its stack and releases everything that it holds.

Checked claims:

* `rejectReturned`: from the return of `Invalid` the call returns false, and the state is rejected.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ConnectContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r z : Nat → Word} {a a' cell n c code : Word}
  {pow : Consensus.PowParams} {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader}
  {rest : Branch} {t : FlagTree} {F F' : List (Word × Nat)} {coins : UtxoSet}
  {spent len total cost : Nat} {m m1 heap : Memory} {o : RunOwn} {x : Option Hash256}
  {site : ConnectSite B K r pow s b e rest n c t F m} {sx sy : Text}

set_option maxRecDepth 131072 in
/-- From the return of `Invalid` the function rejects the block. -/
theorem rejectReturned (tools : EarlyTools B lib m) (text : Linked p CoreBlockRV64.image m)
    (start : EndOpen site lib cell x coins spent F' o len m1)
    (desk : Desk p H (rejectRanges r a a') (r 2 - 3120#64) (r 12) a a' m1)
    (one : Part (a, 32) (r 2 - 2152#64, 2032)) (two : Part (a', 32) (r 2 - 2152#64, 2032))
    (regs : CleanupRegs r z) (z8 : z 8 = a) (z18 : z 18 = a') (z10 : z 10 = 0#64)
    (xat : sx.at_ = a) (yat : sy.at_ = a')
    (recorded : Recorded p H (rejectRanges r a a') (r 12) code cost [sy, sx] m1 heap)
    (still : Frozen p m1 heap) (few : spent + cost ≤ total) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 4028#64, z, heap⟩ (BlockRejected site total code) := by
  have stack := site.stack
  have now : EndOpen site lib cell x coins (spent + cost) F' o len heap := by
    obtain ⟨_, _, _, _, _, _, texts⟩ := recorded
    exact start.beside texts.step still (connectDesk_places one two)
  have z2 := regs.u2
  have u2 := regs.u2
  have code0 := connectAmount_loaded (now.saved.code .connectBlock)
  have held : Frozen p m1 heap ∧ True := ⟨still, trivial⟩
  clear still
  rv_run code0
  refine leads_pause (known := fun mid => Changes [(r 2 - 3080#64, 8)] heap mid ∧
    readLE mid (r 2 - 3080#64) 8 = 0#64) ⟨by region, by rv_fact⟩ ?_
  rintro mid ⟨stored, value⟩
  have still6 := changes_frozen (p := p) stored (by simpa using by region)
  have step4 : Since H [] [(r 2 - 3080#64, 8)] 0 heap mid := .changes stored
    (List.forall_mem_singleton.mpr (taken_part (now.memory.over.mine _ (.head _))
      (show Part (r 2 - 3080#64, 8) (connectStack r) by region)))
  replace recorded := recorded.quiet step4
    (List.forall_mem_singleton.mpr ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), .refl⟩)
    (List.forall_mem_cons.mpr ⟨List.forall_mem_singleton.mpr (by
        rw [yat]
        exact (show Apart (r 2 - 3080#64, 8) (r 2 - 2152#64, 2032) by region).mono_right two),
      List.forall_mem_singleton.mpr (List.forall_mem_singleton.mpr (by
        rw [xat]
        exact (show Apart (r 2 - 3080#64, 8) (r 2 - 2152#64, 2032) by region).mono_right one))⟩)
    desk.stateTaken (List.forall_mem_singleton.mpr
      ((site.gaps _ verdict_outside).1.symm.mono
        (show Part (r 2 - 3080#64, 8) (connectStack r) by region)))
  replace now := now.beside step4 still6 (List.forall_mem_singleton.mpr
    (.inl ⟨_, .tail _ (.head _), show Part (r 2 - 3080#64, 8) (r 2 - 3088#64, 16) by region⟩))
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 4042#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact z2
  have w8 : w 8 = a := by subst regs'; exact z8
  have w10 : w 10 = a' := by subst regs'; rfl
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w8 w10 z2 z8 z10 z18
    subst regs'
    rv_keeps)
  clear regs' u2 z2 z8 z10 z18
  obtain ⟨u', v', _, _, texts⟩ := recorded.texts
  have code8 := text.frozen ((start.memory.over.same.trans held.1).trans still6)
  have call4 := texts.dispose (w := w) (x := sy) (cell := cell) (by simp) yat
    now.saved.host code8 tools.cover desk.stack desk.stackTaken desk.two desk.twoGap
    (by rw [w1]; decide) w2 w10
  refine leads_handed call4 now.saved.host.keep ?_
  rw [w1]
  rintro q5 out6 top5 kept5 - step5 still7
  have slotTaken : H.Owned m1 (r 2 - 3080#64) 8 := taken_part
    (start.memory.over.mine _ (.head _))
    (show Part (r 2 - 3080#64, 8) (connectStack r) by region)
  have offY : ∀ g ∈ sy.blocks, Apart g (r 2 - 3080#64, 8) := fun g mem =>
    (texts.new sy (by simp) g mem).apart slotTaken
  have mine4 : H.Owned mid (r 2 - 3080#64) 8 := texts.step.owned slotTaken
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
  have w10 : w 10 = a := by subst regs'; rfl
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w10 s2 s8
    subst regs'
    rv_keeps)
  clear regs' u2 s2 s8
  obtain ⟨u1, v1, _, _, texts⟩ := recorded.texts
  have code10 := code8.frozen still7
  have call5 := texts.dispose (w := w) (x := sx) (cell := cell) (by simp) xat
    (now.saved.host.frozen still7) code10 tools.cover desk.stack desk.stackTaken desk.one
    desk.oneGap (by rw [w1]; decide) w2 w10
  refine leads_handed call5 now.saved.host.keep ?_
  rw [w1]
  rintro q6 out7 top6 kept6 - step6 still8
  have value6 : readLE out7 (r 2 - 3080#64) 8 = 0#64 := by
    have copy := step6.kept (step5.mine mine4 offY)
      (fun g mem => (texts.new sx (by simp) g mem).apart slotTaken)
      (List.forall_mem_singleton.mpr (by region))
    rv_fact
  replace recorded := recorded.pop (us := []) desk step6 (by simp)
  have t2 := top6.trans w2
  replace regs : CleanupRegs r q6 := regs.after (by rv_keeps)
  have code11 := ((connectAmount_loaded (now.saved.code .connectBlock)).frozen still7).frozen still8
  have u2 := regs.u2
  rv_run code11 210
  obtain ⟨fin, rejected⟩ := recorded.finish
  have same : Frozen p m1 out7 := held.1.trans still6 |>.trans still7 |>.trans still8
  have done := start.beside fin same (connectDesk_places one two)
  exact rejectEnd tools (regs.after (by rv_keeps)) done value6 rejected start.memory.mine
    start.memory.over.mine (by omega)

end BtcLean.Impl.ISA.RV64.Chain
