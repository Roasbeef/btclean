import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectEnd
import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectParts
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunDiscard
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunFault

/-!
# A rejection while the state of the transaction still exists

Four rejections in the loop happen while the state object of the transaction is in scope. The
function returns the two strings of this object before it leaves. Their blocks are not the
function's own: the callee that filled the object made them.

Checked claims:

* `rejectState`: after the strings on the stack the function returns the two strings of the object,
  and the call returns false.
* `rejectEmpty`: the same from the return of `Invalid`, when the object has no text.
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
  {rest : Branch} {t : FlagTree} {F F' cs ds : List (Word × Nat)} {coins : UtxoSet}
  {spent len total cost j k : Nat} {m m1 heap : Memory} {o : RunOwn} {x : Option Hash256}
  {site : ConnectSite B K r pow s b e rest n c t F m} {sx sy : Text}

set_option maxRecDepth 131072 in
/-- The function returns the two strings of the state object and rejects the block. -/
theorem rejectState (tools : EarlyTools B lib m) (text : Linked p CoreBlockRV64.image m)
    (now : EndOpen site lib cell x coins spent F' o len heap)
    (regs : CleanupRegs r z) (z22 : z 22 = r 2 - 456#64) (z23 : z 23 = r 2 - 488#64)
    (value : readLE heap (r 2 - 3080#64) 8 = 0#64)
    (rejected : RejectedState p H (r 12) code m1 heap)
    (owned : ∀ g ∈ o.ranges, H.Owned m1 g.1 g.2)
    (caller : ∀ q ∈ connectStack r :: (K.ranges ++ connectOutside r n), H.Owned m1 q.1 q.2)
    (one : StringAt p H (r 2 - 456#64) k cs heap) (two : StringAt p H (r 2 - 488#64) j ds heap)
    (old : ∀ q ∈ cs ++ ds, H.Owned m1 q.1 q.2)
    (made : ∀ q ∈ cs ++ ds, ∀ y, H.taken m y → Outside F y → ¬Hits q y)
    (foreign : ∀ q ∈ cs ++ ds,
      ∀ f ∈ F' ++ (o.ranges ++ connectStack r :: (K.ranges ++ connectOutside r n)), Apart q f)
    (apart : ∀ q ∈ ds, ∀ w ∈ cs, Apart q w) (few : spent ≤ total) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 7462#64, z, heap⟩ (BlockRejected site total code) := by
  have stack := site.stack
  have mine : H.Owned heap (connectStack r).1 (connectStack r).2 := now.memory.over.mine _ (.head _)
  have mark : (r 12, 72) ∈ connectStack r :: (K.ranges ++ connectOutside r n) :=
    .tail _ (List.mem_append_right _ verdict_outside)
  have verdictOff : Apart (r 12, 72) (connectStack r) := (site.gaps _ verdict_outside).1
  have markOwn : H.Owned heap (r 12) 72 := now.memory.over.mine _ mark
  have stacked : (connectStack r) ∈
      o.ranges ++ connectStack r :: (K.ranges ++ connectOutside r n) :=
    List.mem_append_right _ (.head _)
  have cells : (r 12, 72) ∈ o.ranges ++ connectStack r :: (K.ranges ++ connectOutside r n) :=
    List.mem_append_right _ mark
  have belowStack : Part (r 2 - 3120#64 - 4128#64, 4128) (connectStack r) := by region
  have belowScratch : Part (r 2 - 3120#64 - 4128#64, 4128) (r 2 - 1051696#64, 1048592) := by
    region
  have slotPart : Part (r 2 - 3080#64, 8) (connectStack r) := by region
  have slotTaken : H.Owned heap (r 2 - 3080#64) 8 := taken_part mine slotPart
  have threads := one.used
  have others := two.used
  have belowTaken : H.Owned heap (r 2 - 3120#64 - 4128#64) 4128 := taken_part mine belowStack
  have code0 := connectState_loaded (now.saved.code .connectBlock)
  rv_run code0
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 7472#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact regs.u2
  have w10 : w 10 = r 2 - 456#64 := by subst regs'; rv_fact
  have w23 : w 23 = r 2 - 488#64 := by subst regs'; exact z23
  replace regs : CleanupRegs r w := regs.after (by
    clear w1 w2 w10 w23 z22 z23
    subst regs'
    rv_keeps)
  clear regs' z22 z23
  have code' := text.frozen now.memory.over.same
  have first := leads_dispose (r := w) (n := k) (bs := cs) now.saved.host code' tools.cover
    (by rw [w1]; decide) (by rw [w2]; region) (by rw [w10]; region) (by rw [w2]; exact belowTaken)
    (by rw [w2, w10]; region) (by rw [w10]; exact one)
  refine leads_handed first now.saved.host.keep ?_
  rw [w1]
  rintro q out top kept - step still
  rw [w2] at step
  have freedOne (g : Word × Nat) (mem : g ∈ cs) := foreign g (List.mem_append_left _ mem)
  have value1 : readLE out (r 2 - 3080#64) 8 = 0#64 := by
    have copy := step.kept slotTaken
      (fun g mem => (freedOne g mem _ (List.mem_append_right _ stacked)).mono_right slotPart)
      (List.forall_mem_singleton.mpr (by region))
    rv_fact
  have rejected1 := rejected.after step markOwn
    (List.forall_mem_append.mpr
      ⟨fun g mem => freedOne g mem _ (List.mem_append_right _ cells),
      List.forall_mem_singleton.mpr (verdictOff.symm.mono belowStack)⟩)
    (fun g mem => ⟨(threads g mem).1, old g (List.mem_append_left _ mem)⟩)
  have two1 : StringAt p H (r 2 - 488#64) j ds out := by
    refine two.past step (taken_part (now.memory.over.mine _ (.head _))
      (show Part (r 2 - 488#64, 32) (connectStack r) by region))
      (List.forall_mem_singleton.mpr (by region))
      (fun g mem => (freedOne g mem _ (List.mem_append_right _ stacked)).mono_right (by region))
      fun q mem g inside eq => ?_
    refine apart q mem g inside q.1 ?_ ?_
    · rw [Hits, BitVec.sub_self]
      exact (others q mem).1
    · rw [eq, Hits, BitVec.sub_self]
      exact (threads g inside).1
  replace now := now.discard step still
    (fun y own gap => outside_iff.mpr fun g mem => made g (List.mem_append_left _ mem) y own gap)
    freedOne (fun g mem => (threads g mem).1) (List.forall_mem_singleton.mpr belowScratch)
  have belowTaken1 : H.Owned out (r 2 - 3120#64 - 4128#64) 4128 :=
    taken_part (now.memory.over.mine _ (.head _)) belowStack
  have q2 := top.trans w2
  have q23 := (kept 23 (by decide)).trans w23
  replace regs : CleanupRegs r q := regs.after (by rv_keeps)
  clear w1 w10 w23 w2 kept top first
  have code1 := connectState_loaded (now.saved.code .connectBlock)
  have u2 := regs.u2
  rv_run code1
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 7482#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact q2
  have w10 : w 10 = r 2 - 488#64 := by subst regs'; rv_fact
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w10 q2 q23
    subst regs'
    rv_keeps)
  clear regs' u2 q2 q23
  have code2 := code'.frozen still
  have second := leads_dispose (r := w) (n := j) (bs := ds) (now.saved.host) code2 tools.cover
    (by rw [w1]; decide) (by rw [w2]; region) (by rw [w10]; region) (by rw [w2]; exact belowTaken1)
    (by rw [w2, w10]; region) (by rw [w10]; exact two1)
  refine leads_handed second now.saved.host.keep ?_
  rw [w1]
  rintro q3 out2 top3 kept3 - step2 still2
  rw [w2] at step2
  have freedTwo (g : Word × Nat) (mem : g ∈ ds) := foreign g (List.mem_append_right _ mem)
  have value2 : readLE out2 (r 2 - 3080#64) 8 = 0#64 := by
    have copy := step2.kept (taken_part (now.memory.over.mine _ (.head _)) slotPart)
      (fun g mem => (freedTwo g mem _ (List.mem_append_right _ stacked)).mono_right slotPart)
      (List.forall_mem_singleton.mpr (by region))
    rv_fact
  have rejected2 := rejected1.after step2 (now.memory.over.mine _ mark)
    (List.forall_mem_append.mpr
      ⟨fun g mem => freedTwo g mem _ (List.mem_append_right _ cells),
      List.forall_mem_singleton.mpr (verdictOff.symm.mono belowStack)⟩)
    (fun g mem => ⟨(others g mem).1, old g (List.mem_append_right _ mem)⟩)
  replace now := now.discard step2 still2
    (fun y own gap => outside_iff.mpr fun g mem => made g (List.mem_append_right _ mem) y own gap)
    freedTwo (fun g mem => (others g mem).1) (List.forall_mem_singleton.mpr belowScratch)
  have t2 := top3.trans w2
  replace regs : CleanupRegs r q3 := regs.after (by rv_keeps)
  have code3 := connectState_loaded (now.saved.code .connectBlock)
  have u2 := regs.u2
  rv_run code3
  exact rejectEnd tools (regs.after (by rv_keeps)) now value2 rejected2 owned caller (by omega)

set_option maxRecDepth 131072 in
/-- From the return of `Invalid` the function returns all four strings and rejects the block. -/
theorem rejectEmpty (tools : EarlyTools B lib m) (text : Linked p CoreBlockRV64.image m)
    (start : EndOpen site lib cell x coins spent F' o len m1)
    (desk : Desk p H (rejectRanges r a a') (r 2 - 3120#64) (r 12) a a' m1)
    (one : Part (a, 32) (r 2 - 2152#64, 1656)) (two : Part (a', 32) (r 2 - 2152#64, 1656))
    (empty : EmptyState p H (txState r) m1)
    (regs : CleanupRegs r z) (z8 : z 8 = a) (z18 : z 18 = a') (z10 : z 10 = 0#64)
    (z22 : z 22 = r 2 - 456#64) (z23 : z 23 = r 2 - 488#64)
    (xat : sx.at_ = a) (yat : sy.at_ = a')
    (recorded : Recorded p H (rejectRanges r a a') (r 12) code cost [sy, sx] m1 heap)
    (still : Frozen p m1 heap) (few : spent + cost ≤ total) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 7438#64, z, heap⟩ (BlockRejected site total code) := by
  have stack := site.stack
  have now : EndOpen site lib cell x coins (spent + cost) F' o len heap := by
    obtain ⟨_, _, _, _, _, _, texts⟩ := recorded
    exact start.beside texts.step still
      (connectDesk_places (one.trans (by region)) (two.trans (by region)))
  have z2 := regs.u2
  have u2 := regs.u2
  have code0 := connectState_loaded (now.saved.code .connectBlock)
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
        exact (show Apart (r 2 - 3080#64, 8) (r 2 - 2152#64, 1656) by region).mono_right two),
      List.forall_mem_singleton.mpr (List.forall_mem_singleton.mpr (by
        rw [xat]
        exact (show Apart (r 2 - 3080#64, 8) (r 2 - 2152#64, 1656) by region).mono_right one))⟩)
    desk.stateTaken (List.forall_mem_singleton.mpr
      ((site.gaps _ verdict_outside).1.symm.mono
        (show Part (r 2 - 3080#64, 8) (connectStack r) by region)))
  replace now := now.beside step4 still6 (List.forall_mem_singleton.mpr
    (.inl ⟨_, .tail _ (.head _), show Part (r 2 - 3080#64, 8) (r 2 - 3088#64, 16) by region⟩))
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 7452#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact z2
  have w8 : w 8 = a := by subst regs'; exact z8
  have w10 : w 10 = a' := by subst regs'; rfl
  have w22 : w 22 = r 2 - 456#64 := by subst regs'; exact z22
  have w23 : w 23 = r 2 - 488#64 := by subst regs'; exact z23
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w8 w10 w22 w23 z2 z8 z10 z18 z22 z23
    subst regs'
    rv_keeps)
  clear regs' u2 z2 z8 z10 z18 z22 z23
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
  have s22 := (kept5 22 (by decide)).trans w22
  have s23 := (kept5 23 (by decide)).trans w23
  replace regs : CleanupRegs r q5 := regs.after (by rv_keeps)
  have code9 := (connectState_loaded (now.saved.code .connectBlock)).frozen still7
  have u2 := regs.u2
  rv_run code9
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 7462#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact s2
  have w10 : w 10 = a := by subst regs'; rfl
  have w22 : w 22 = r 2 - 456#64 := by subst regs'; exact s22
  have w23 : w 23 = r 2 - 488#64 := by subst regs'; exact s23
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w10 w22 w23 s2 s8 s22 s23
    subst regs'
    rv_keeps)
  clear regs' u2 s2 s8 s22 s23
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
  have t22 := (kept6 22 (by decide)).trans w22
  have t23 := (kept6 23 (by decide)).trans w23
  replace regs : CleanupRegs r q6 := regs.after (by rv_keeps)
  obtain ⟨fin, rejected⟩ := recorded.finish
  have same : Frozen p m1 out7 := held.1.trans still6 |>.trans still7 |>.trans still8
  have done := start.beside fin same
    (connectDesk_places (one.trans (by region)) (two.trans (by region)))
  have object : Part (txState r, 72) (connectStack r) := by
    unfold txState
    region
  have offObject : ∀ q ∈ rejectRanges r a a', Apart q (txState r, 72) := by
    simp only [rejectRanges, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    unfold txState at object ⊢
    exact ⟨by region,
      ((show Apart (r 2 - 496#64, 72) (r 2 - 2152#64, 1656) by region).mono_right one).symm,
      ((show Apart (r 2 - 496#64, 72) (r 2 - 2152#64, 1656) by region).mono_right two).symm,
      (site.gaps _ verdict_outside).1.mono_right object, by region⟩
  have objectTaken : H.Owned m1 (txState r) 72 :=
    taken_part (start.memory.over.mine _ (.head _)) object
  have copy := fin.copy objectTaken offObject
  have object' : EmptyState p H (txState r) out7 := empty.copied copy (fin.owned objectTaken)
  obtain ⟨reason, message⟩ := object'.texts
  have at8 : txState r + 8#64 = r 2 - 488#64 := by unfold txState; bv_decide
  have at40 : txState r + 40#64 = r 2 - 456#64 := by unfold txState; bv_decide
  rw [at8] at reason
  rw [at40] at message
  exact rejectState (cs := []) (ds := []) tools text done (regs.after (by rv_keeps)) t22 t23
    value6 rejected start.memory.mine start.memory.over.mine message reason (by simp) (by simp)
    (by simp) (by simp) (by omega)

end BtcLean.Impl.ISA.RV64.Chain
