import BtcLean.Impl.ISA.RV64.Chain.Connect.ConnectStart
import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectLeave
import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectParts
import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectTools

/-!
# `ConnectBlock` rejects a block that does not pass `CheckBlock`

The function looks at the result code. A block with a wrong merkle root may only be damaged, so the
function stops with an error and leaves the block unmarked. For any other code it writes a line into
the log and returns.

Checked claims:

* `rejectPrinted`: for the codes 1 and 4 the call returns false, and the state keeps the rejection.
* `rejectMutated`: for the code 5 the call returns false, and the state has an error.
* `rejectBad`: from the rejection of `CheckBlock` the call ends in one of these two ways.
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
  {F F' : List (Word × Nat)} {spent total : Nat} {m m1 heap : Memory}
  {site : ConnectSite B K r pow s b e rest n c t F m}

set_option maxRecDepth 131072 in
/-- The function rejects a block with a bad header or a bad transaction. -/
theorem rejectPrinted (tools : EarlyTools B lib m) (extra : RejectTools p lib H m)
    (text : Linked p CoreBlockRV64.image m) (regs : EarlyRegs r u) (u8 : u 8 = r 2 - 4208#64)
    (u19 : u 19 = r 12) {code : Word} (other : code = 1#64 ∨ code = 4#64)
    (rejected : RejectedState p H (r 12) code m1 heap)
    (value : readLE heap (r 2 - 3080#64) 8 = 0#64)
    (now : EarlyState V lib cell r K (connectOutside r n) F m s.utxos spent F' [] heap)
    (caller : ∀ q ∈ connectStack r :: (K.ranges ++ connectOutside r n), H.Owned m1 q.1 q.2)
    (all : ∃ k, V.room (r 14) m (k + total)) (few : spent + rejectRoom ≤ total) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 224#64, u, heap⟩ (BlockRejected site total code) := by
  have stack := site.stack
  unfold rejectRoom at few
  have u2 := regs.u2
  have verdict := rejected.result
  have object := site.ready.state.object
  have code' := connectBlocked_loaded (now.saved.code .connectBlock)
  rv_run code'
  rw [show BitVec.signExtend 64 (BitVec.setWidth 32 code) = code by
      rcases other with rfl | rfl <;> decide,
    ite_eq_right (show code ≠ 5#64 by rcases other with rfl | rfl <;> decide)]
  rv_run code'
  refine leads_pause (known := fun mid =>
    Changes [(r 2 - 2704#64, 16), (r 2 - 2224#64, 16)] heap mid) (by region) ?_
  intro mid stores
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 548#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  have w8 : w 8 = r 2 - 4208#64 := by subst regs'; exact u8
  have w10 : w 10 = r 2 - 496#64 := by
    subst regs'
    change r 2 + 18446744073709551120#64 = r 2 - 496#64
    bv_decide
  have w11 : w 11 = r 12 := by
    subst regs'
    change readLE heap (r 2 + 18446744073709548568#64) 8 = r 12
    rw [show r 2 + 18446744073709548568#64 = r 2 - 3048#64 by bv_decide]
    exact now.saved.state
  have w18 : w 18 = r 2 - 496#64 := by
    subst regs'
    change r 2 + 18446744073709551120#64 = r 2 - 496#64
    bv_decide
  replace regs : CleanupRegs r w := regs.cleanup.after (by
    clear u2 u8 u19 w1 w2 w8 w10 w11 w18
    subst regs'
    rv_keeps)
  clear regs' u2 u8 u19
  have still := changes_frozen (p := p) stores (List.forall_mem_cons.mpr
    ⟨show Span p.writable (r 2 - 2704#64) 16 by region, List.forall_mem_singleton.mpr
      (show Span p.writable (r 2 - 2224#64) 16 by region)⟩)
  have written : Since H [] [(r 2 - 2704#64, 16), (r 2 - 2224#64, 16)] 0 heap mid :=
    .changes stores (List.forall_mem_cons.mpr
      ⟨taken_part (now.over.mine _ (.head _))
          (show Part (r 2 - 2704#64, 16) (connectStack r) by region),
        List.forall_mem_singleton.mpr (taken_part (now.over.mine _ (.head _))
          (show Part (r 2 - 2224#64, 16) (connectStack r) by region))⟩)
  have verdictGap := (site.gaps _ verdict_outside).1
  have off {q : Word × Nat} (part : Part q (connectStack r)) : Apart q (r 12, 72) :=
    verdictGap.symm.mono part
  have taken := now.over.mine (r 12, 72) (.tail _ (List.mem_append_right _ verdict_outside))
  replace rejected := rejected.since written taken (List.forall_mem_cons.mpr
    ⟨off (by region), List.forall_mem_singleton.mpr (off (by region))⟩)
  replace value : readLE mid (r 2 - 3080#64) 8 = 0#64 := by
    have copy := written.copy (taken_part (now.over.mine _ (.head _))
      (show Part (r 2 - 3080#64, 8) (connectStack r) by region))
      (List.forall_mem_cons.mpr ⟨by region, List.forall_mem_singleton.mpr (by region)⟩)
    rv_fact
  obtain ⟨-, st⟩ := now.beside written still (List.forall_mem_cons.mpr
    ⟨early_locals (show Part (r 2 - 2704#64, 16) (r 2 - 3040#64, 2920) by region) (by region),
      List.forall_mem_singleton.mpr (early_locals
        (show Part (r 2 - 2224#64, 16) (r 2 - 3040#64, 2920) by region) (by region))⟩)
  have low : w 2 - 16384#64 = r 2 - 19504#64 := by rw [w2, BitVec.sub_sub]; rfl
  have roomy : ∃ k, H.room mid (k + 8) := (st.over.room all (k := 8) (by omega)).imp
    fun _ h => V.room_heap h
  have logTaken : H.Owned mid (r 2 - 19504#64) 16384 := taken_part
    (st.over.mine _ (.head _))
    (show Part (r 2 - 19504#64, 16384) (connectStack r) by region)
  have aTaken : H.Owned mid (r 2 - 496#64) 32 := taken_part (st.over.mine _ (.head _))
    (show Part (r 2 - 496#64, 32) (connectStack r) by region)
  have aOwn : Owned p.readable p.writable 8 (r 2 - 496#64, 32) := by region
  have stateTaken := st.over.mine (r 12, 72) (.tail _ (List.mem_append_right _ verdict_outside))
  obtain ⟨n1, k1, bs1, cs1, one, two, -⟩ := rejected.texts
  have call := leads_stateString (r := w) (m := mid) extra.log (by rw [w1]; decide)
    (by rw [low]; region) (by rw [low]; exact logTaken) roomy
    ⟨by rw [w10]; exact aOwn, by rw [w10]; exact aTaken, by rw [low, w10]; region,
      by rw [w11]; exact object.toShown, ⟨n1, bs1, by rw [w11]; exact one⟩,
      k1, cs1, by rw [w11]; exact two⟩
  refine leads_handed call st.saved.host.keep ?_
  rw [w1, w10, low]
  rintro q out top kept - ⟨step, size, bs, string, new⟩ still2
  have strings : Texts p H [(r 2 - 496#64, 32), (r 2 - 19504#64, 16384)] 0 [] mid mid :=
    Texts.start (.refl ..)
  replace strings := strings.push (t := ⟨r 2 - 496#64, size, bs⟩) step
    (List.forall_mem_cons.mpr ⟨⟨_, .head _, .refl⟩,
      List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩⟩)
    (by simp) string new aTaken (by simp)
  have q2 := top.trans w2
  have q8 := (kept 8 (by decide)).trans w8
  have q18 := (kept 18 (by decide)).trans w18
  replace regs : CleanupRegs r q := regs.after (by rv_keeps)
  clear w1 w2 w8 w10 w11 w18 low call kept top step
  have u2 := regs.u2
  have code' := (connectBlocked_loaded (st.saved.code .connectBlock)).frozen still2
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 570#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact q2
  have w14 : w 14 = r 2 - 496#64 := by
    subst regs'
    change r 2 + 18446744073709551120#64 = r 2 - 496#64
    bv_decide
  have w18 : w 18 = r 2 - 496#64 := by subst regs'; exact q18
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w14 w18 q2 q8 q18
    subst regs'
    rv_keeps)
  clear regs' u2 q2 q8 q18
  have low : w 2 - 16384#64 = r 2 - 19504#64 := by rw [w2, BitVec.sub_sub]; rfl
  have roomy : ∃ k, H.room out (k + 8) := strings.room (d := 12)
    ((st.over.room all (k := 12) (by omega)).imp fun _ h => V.room_heap h) 8 (by decide)
  have live := strings.live _ (List.mem_singleton_self _)
  have logTaken' : H.Owned out (r 2 - 19504#64) 16384 := strings.step.owned logTaken
  have call := leads_write (r := w) (m := out) .nameText rfl extra.log (by rw [w1]; decide)
    (by rw [low]; region) (by rw [low]; exact logTaken') roomy
    ⟨by rw [w14]; exact aOwn.toShown, size, bs, by rw [w14]; exact live⟩
  refine leads_handed call st.saved.host.keep ?_
  rw [w1, low]
  rintro q2' out2 top2 kept2 - step2 still3
  replace strings := strings.quiet step2
    (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩)
    (fun t mem => by
      rw [List.mem_singleton] at mem
      exact List.forall_mem_singleton.mpr (by
        rw [mem]
        change Apart (r 2 - 19504#64, 16384) (r 2 - 496#64, 32)
        region))
  have t2 := top2.trans w2
  have t18 := (kept2 18 (by decide)).trans w18
  replace regs : CleanupRegs r q2' := regs.after (by rv_keeps)
  clear w1 w2 w14 w18 low call kept2 top2 step2 live
  have u2 := regs.u2
  have code' := (connectBlocked_loaded (st.saved.code .connectBlock)).frozen
    (still2.trans still3)
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 580#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact t2
  have w10 : w 10 = r 2 - 496#64 := by
    subst regs'
    change r 2 + 18446744073709551120#64 = r 2 - 496#64
    bv_decide
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w10 t2 t18
    subst regs'
    rv_keeps)
  clear regs' u2 t2 t18
  have below : Part (r 2 - 3120#64 - 4272#64, 4272) (connectStack r) := by region
  have later : Frozen p mid out2 := still2.trans still3
  have call := strings.dispose (w := w) (sp := r 2 - 3120#64) (cell := cell)
    (List.mem_singleton_self _) rfl (st.saved.host.frozen later)
    (text.frozen (st.over.same.trans later)) tools.cover (by region)
    (taken_part (st.over.mine _ (.head _)) below) aOwn
    (show Apart (r 2 - 3120#64 - 4272#64, 4272) (r 2 - 496#64, 32) by region)
    (by rw [w1]; decide) w2 w10
  refine leads_handed call st.saved.host.keep ?_
  rw [w1]
  rintro q3 out3 top3 kept3 - step3 still4
  replace strings := strings.pop (us := []) (vs := []) step3
    (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _),
      show Part (r 2 - 3120#64 - 4272#64, 4272) (r 2 - 19504#64, 16384) by region⟩)
    (by simp)
  have v2 := top3.trans w2
  replace regs : CleanupRegs r q3 := regs.after (by rv_keeps)
  clear w1 w2 w10 call kept3 top3 step3
  have u2 := regs.u2
  have code' := (connectBlocked_loaded (st.saved.code .connectBlock)).frozen
    ((still2.trans still3).trans still4)
  rv_run code' 88
  have same : Since H [] [(r 2 - 496#64, 32), (r 2 - 19504#64, 16384)] (0 + 4 + 4 + 0) mid out3 :=
    strings.step
  obtain ⟨-, done⟩ := st.beside strings.step (later.trans still4)
    (List.forall_mem_cons.mpr ⟨early_locals
      (show Part (r 2 - 496#64, 32) (r 2 - 3040#64, 2920) by region) (by region),
      List.forall_mem_singleton.mpr (early_calls
        (show Part (r 2 - 19504#64, 16384) (r 2 - 1051696#64, 1048600) by region))⟩)
  have apart : ∀ q ∈ [(r 2 - 496#64, 32), (r 2 - 19504#64, 16384)], Apart q (r 12, 72) :=
    List.forall_mem_cons.mpr ⟨off (show Part (r 2 - 496#64, 32) (connectStack r) by region),
      List.forall_mem_singleton.mpr
        (off (show Part (r 2 - 19504#64, 16384) (connectStack r) by region))⟩
  have last := rejected.since strings.step stateTaken apart
  replace value : readLE out3 (r 2 - 3080#64) 8 = 0#64 := by
    have copy := strings.step.copy (taken_part (st.over.mine _ (.head _))
      (show Part (r 2 - 3080#64, 8) (connectStack r) by region))
      (List.forall_mem_cons.mpr ⟨by region, List.forall_mem_singleton.mpr (by region)⟩)
    exact (read_copied copy).trans value
  exact rejectLeave site done (regs.after (by rv_keeps)) value last caller (by omega)

/-- The function has found a block that may be corrupt. It returns false. The state is in the mode
for errors and keeps the result code `code`. -/
def BlockFatal (site : ConnectSite B K r pow s b e rest n c t F m) (total : Nat) (code : Word)
    (out : State) : Prop :=
  ∃ coins F', BlockReturned site coins total 0#64 F' out ∧ readLE out.mem (r 12) 4 = 2#64 ∧
    readLE out.mem (r 12 + 4#64) 4 = code

set_option maxRecDepth 131072 in
/-- The function stops with an error when the merkle root of the block does not match. -/
theorem rejectMutated (tools : EarlyTools B lib m) (extra : RejectTools p lib H m)
    (text : Linked p CoreBlockRV64.image m) (regs : EarlyRegs r u)
    (u18 : u 18 = r 10) (u19 : u 19 = r 12) (rejected : RejectedState p H (r 12) 5#64 m1 heap)
    (now : EarlyState V lib cell r K (connectOutside r n) F m s.utxos spent F' [] heap)
    (all : ∃ k, V.room (r 14) m (k + total)) (few : spent + rejectRoom ≤ total) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 224#64, u, heap⟩ (BlockFatal site total 5#64) := by
  have stack := site.stack
  unfold rejectRoom at few
  have u2 := regs.u2
  have verdict := rejected.result
  have object := site.ready.state.object
  obtain ⟨manager, managerFixed⟩ := site.manager
  have notifications := site.notifications
  have pointer : readLE heap (r 10 + 80#64) 8 = n := by
    have := site.pointer
    have := fixed_copy now.over.same managerFixed
    rv_fact
  have code' := connectBlocked_loaded (now.saved.code .connectBlock)
  rv_run code'
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 272#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  have w9 : w 9 = r 12 := by subst regs'; rv_fact
  have w10 : w 10 = r 2 - 496#64 := by
    subst regs'
    change r 2 + 18446744073709551120#64 = r 2 - 496#64
    bv_decide
  have w18 : w 18 = r 2 - 496#64 := by
    subst regs'
    change r 2 + 18446744073709551120#64 = r 2 - 496#64
    bv_decide
  have w19 : w 19 = 4096#64 := by subst regs'; rfl
  replace regs : CleanupRegs r w := regs.cleanup.after (by
    clear u2 u18 u19 w1 w2 w9 w10 w18 w19
    subst regs'
    rv_keeps)
  clear regs' u2 u18 u19 pointer
  have low : w 2 - 16384#64 = r 2 - 19504#64 := by rw [w2, BitVec.sub_sub]; rfl
  have roomy : ∃ k, H.room heap (k + 8) := (now.over.room all (k := 8) (by omega)).imp
    fun _ h => V.room_heap h
  have owned {q : Word × Nat} (part : Part q (connectStack r)) : H.Owned heap q.1 q.2 :=
    taken_part (now.over.mine _ (.head _)) part
  have logTaken : H.Owned heap (r 2 - 19504#64) 16384 :=
    owned (show Part (r 2 - 19504#64, 16384) (connectStack r) by region)
  have verdictGap := (site.gaps _ verdict_outside).1
  have off {q : Word × Nat} (part : Part q (connectStack r)) : Apart q (r 12, 72) :=
    verdictGap.symm.mono part
  have stateTaken := now.over.mine (r 12, 72) (.tail _ (List.mem_append_right _ verdict_outside))
  have call := leads_translate (r := w) (m := heap) extra.log (by rw [w1]; decide)
    (by rw [low]; region) (by rw [low]; exact logTaken) roomy
    ⟨by rw [w10]; region, by
      rw [w10]; exact owned (show Part (r 2 - 496#64, 64) (connectStack r) by region),
      by rw [low, w10]; region⟩
  refine leads_handed call now.saved.host.keep ?_
  rw [w1, w10, low]
  rintro q out top kept - ⟨step, size, bs, size', cs, -, -, one, two, new, apart⟩ still
  have q2 := top.trans w2
  have q8 := kept 8 (by decide)
  have q9 := (kept 9 (by decide)).trans w9
  have q18 := (kept 18 (by decide)).trans w18
  have q19 := (kept 19 (by decide)).trans w19
  replace regs : CleanupRegs r q := regs.after (by rv_keeps)
  clear w1 w2 w9 w10 w18 w19 low call kept top
  have strings : Texts p H [(r 2 - 496#64, 64), (r 12, 4), (r 2 - 19504#64, 16384),
      (r 2 - 3080#64, 8)] 8 [⟨r 2 - 496#64 + 32#64, size', cs⟩, ⟨r 2 - 496#64, size, bs⟩]
      heap out := by
    refine ⟨step.parts (List.forall_mem_cons.mpr ⟨⟨_, .head _, .refl⟩,
      List.forall_mem_singleton.mpr ⟨_, .tail _ (.tail _ (.head _)), .refl⟩⟩), ?_, ?_, ?_, ?_⟩
    · exact List.forall_mem_cons.mpr ⟨two, List.forall_mem_singleton.mpr one⟩
    · exact List.forall_mem_cons.mpr ⟨fun g mem => new g (List.mem_append_right _ mem),
        List.forall_mem_singleton.mpr fun g mem => new g (List.mem_append_left _ mem)⟩
    · exact List.forall_mem_cons.mpr
        ⟨owned (show Part (r 2 - 496#64 + 32#64, 32) (connectStack r) by region),
          List.forall_mem_singleton.mpr
            (owned (show Part (r 2 - 496#64, 32) (connectStack r) by region))⟩
    · refine List.pairwise_cons.mpr ⟨List.forall_mem_singleton.mpr ⟨?_, ?_⟩,
        List.pairwise_singleton _ _⟩
      · change Apart (r 2 - 496#64 + 32#64, 32) (r 2 - 496#64, 32)
        region
      · exact fun g first z second => (apart z second g first).symm
  have mode : readLE out (r 12) 4 = 1#64 := by
    have copy := step.copy (taken_part stateTaken (show Part (r 12, 4) (r 12, 72) by region))
      (List.forall_mem_cons.mpr
        ⟨(off (show Part (r 2 - 496#64, 64) (connectStack r) by region)).mono_right (by region),
        List.forall_mem_singleton.mpr
          ((off (show Part (r 2 - 19504#64, 16384) (connectStack r) by region)).mono_right
            (by region))⟩)
    exact (read_copied copy).trans rejected.mode
  have u2 := regs.u2
  have code' := (connectBlocked_loaded (now.saved.code .connectBlock)).frozen still
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 282#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact q2
  have w11 : w 11 = r 12 := by subst regs'; rfl
  have w18 : w 18 = r 2 - 496#64 := by subst regs'; exact q18
  have w19 : w 19 = 4096#64 := by subst regs'; exact q19
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w11 w18 w19 q2 q8 q9 q18 q19
    subst regs'
    rv_keeps)
  clear regs' u2 q2 q8 q9 q18 q19
  have low : w 2 - 16384#64 = r 2 - 19504#64 := by rw [w2, BitVec.sub_sub]; rfl
  have roomy' : ∃ k, H.room out (k + 8) := strings.room (d := 16)
    ((now.over.room all (k := 16) (by omega)).imp fun _ h => V.room_heap h) 8 (by decide)
  have call := leads_fatal (r := w) (m := out) extra.log (by rw [w1]; decide)
    (by rw [low]; region) (by rw [low]; exact strings.step.owned logTaken) roomy'
    ⟨by rw [w11]; region, by rw [w11]; exact strings.step.owned stateTaken,
      by rw [low, w11]; exact off (show Part (r 2 - 19504#64, 16384) (connectStack r) by region),
      by rw [w11]; exact mode⟩
  refine leads_handed call now.saved.host.keep ?_
  rw [w1, w11, low]
  rintro q2' out2 top kept - ⟨step2, mode2, q10⟩ still2
  replace strings := strings.quiet step2
    (List.forall_mem_cons.mpr ⟨⟨_, .tail _ (.head _), .refl⟩,
      List.forall_mem_singleton.mpr ⟨_, .tail _ (.tail _ (.head _)), .refl⟩⟩)
    (fun t mem => by
      have part : Part (t.at_, 32) (connectStack r) := by
        rcases List.mem_cons.mp mem with rfl | mem
        · change Part (r 2 - 496#64 + 32#64, 32) (connectStack r)
          region
        · rw [List.mem_singleton] at mem
          subst mem
          change Part (r 2 - 496#64, 32) (connectStack r)
          region
      have apartState : Apart (r 12, 4) (t.at_, 32) :=
        ((off part).symm).mono (show Part (r 12, 4) (r 12, 72) by region)
      have apartStack : Apart (r 2 - 19504#64, 16384) (t.at_, 32) := by
        rcases List.mem_cons.mp mem with rfl | mem
        · change Apart (r 2 - 19504#64, 16384) (r 2 - 496#64 + 32#64, 32)
          region
        · rw [List.mem_singleton] at mem
          subst mem
          change Apart (r 2 - 19504#64, 16384) (r 2 - 496#64, 32)
          region
      exact List.forall_mem_cons.mpr ⟨apartState, List.forall_mem_singleton.mpr apartStack⟩)
  have t2 := top.trans w2
  have t18 := (kept 18 (by decide)).trans w18
  have t19 := (kept 19 (by decide)).trans w19
  replace regs : CleanupRegs r q2' := regs.after (by rv_keeps)
  clear w1 w2 w11 w18 w19 low call kept top mode
  have u2 := regs.u2
  have code' := (connectBlocked_loaded (now.saved.code .connectBlock)).frozen
    (still.trans still2)
  have same2 : Frozen p heap out2 ∧ True := ⟨still.trans still2, trivial⟩
  rv_run code'
  refine leads_pause (known := fun mid => Changes [(r 2 - 3080#64, 8)] out2 mid ∧
    readLE mid (r 2 - 3080#64) 8 = 0#64) ⟨by region, by rv_fact⟩ ?_
  rintro mid ⟨stored, value⟩
  have still3 := changes_frozen (p := p) stored (List.forall_mem_singleton.mpr
    (show Span p.writable (r 2 - 3080#64) 8 by region))
  have valueTaken : H.Owned heap (r 2 - 3080#64) 8 :=
    owned (show Part (r 2 - 3080#64, 8) (connectStack r) by region)
  have step3 : Since H [] [(r 2 - 3080#64, 8)] 0 out2 mid := .changes stored
    (List.forall_mem_singleton.mpr (strings.step.owned valueTaken))
  replace mode2 : readLE mid (r 12) 4 = 2#64 := by
    have copy := step3.copy (strings.step.owned
      (taken_part stateTaken (show Part (r 12, 4) (r 12, 72) by region)))
      (List.forall_mem_singleton.mpr ((off (show Part (r 2 - 3080#64, 8) (connectStack r) by
        region)).mono_right (by region)))
    exact (read_copied copy).trans mode2
  replace strings := strings.quiet step3
    (List.forall_mem_singleton.mpr ⟨_, .tail _ (.tail _ (.tail _ (.head _))), .refl⟩)
    (fun t mem => List.forall_mem_singleton.mpr (by
      rcases List.mem_cons.mp mem with rfl | mem
      · change Apart (r 2 - 3080#64, 8) (r 2 - 496#64 + 32#64, 32)
        region
      · rw [List.mem_singleton] at mem
        subst mem
        change Apart (r 2 - 3080#64, 8) (r 2 - 496#64, 32)
        region))
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 302#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact t2
  have w10 : w 10 = r 2 - 496#64 + 32#64 := by
    subst regs'
    change r 2 + 18446744073709551152#64 = r 2 - 496#64 + 32#64
    bv_decide
  have w18 : w 18 = r 2 - 496#64 := by subst regs'; exact t18
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w10 w18 t2 t18 t19
    subst regs'
    rv_keeps)
  clear regs' u2 t2 t18 t19
  have belowPart : Part (r 2 - 3120#64 - 4272#64, 4272) (connectStack r) := by region
  have latest : Frozen p heap mid := same2.1.trans still3
  have call := strings.dispose (w := w) (sp := r 2 - 3120#64) (cell := cell)
    (x := ⟨r 2 - 496#64 + 32#64, size', cs⟩) (List.mem_cons_self ..) rfl
    (now.saved.host.frozen latest) (text.frozen (now.over.same.trans latest)) tools.cover
    (by region) (owned belowPart)
    (show Owned p.readable p.writable 8 (r 2 - 496#64 + 32#64, 32) by region)
    (show Apart (r 2 - 3120#64 - 4272#64, 4272) (r 2 - 496#64 + 32#64, 32) by region)
    (by rw [w1]; decide) w2 w10
  refine leads_handed call now.saved.host.keep ?_
  rw [w1]
  rintro q3 out3 top3 kept3 - step4 still4
  have inside : ∀ z ∈ [below (r 2 - 3120#64)], ∃ x ∈ [(r 2 - 496#64, 64), (r 12, 4),
      (r 2 - 19504#64, 16384), (r 2 - 3080#64, 8)], Part z x :=
    List.forall_mem_singleton.mpr ⟨_, .tail _ (.tail _ (.head _)),
      show Part (r 2 - 3120#64 - 4272#64, 4272) (r 2 - 19504#64, 16384) by region⟩
  have freeCs : ∀ g ∈ cs, ∀ {a : Word} {size : Nat}, H.Owned heap a size → Apart g (a, size) :=
    fun g mem _ _ own => (strings.new _ (.head _) g mem).apart own
  have freeBs : ∀ g ∈ bs, ∀ {a : Word} {size : Nat}, H.Owned heap a size → Apart g (a, size) :=
    fun g mem _ _ own => (strings.new _ (.tail _ (.head _)) g mem).apart own
  have belowOff {a : Word} {size : Nat} (part : Part (a, size) (connectStack r))
      (gap : Apart (r 2 - 3120#64 - 4272#64, 4272) (a, size)) :
      ∀ z ∈ [below (r 2 - 3120#64)], Apart z (a, size) := List.forall_mem_singleton.mpr gap
  have value4 : readLE out3 (r 2 - 3080#64) 8 = 0#64 := by
    have copy := step4.kept (strings.step.owned valueTaken)
      (fun g mem => freeCs g mem valueTaken)
      (belowOff (show Part (r 2 - 3080#64, 8) (connectStack r) by region) (by region))
    exact (read_copied copy).trans value
  have stateWord : Part (r 12, 4) (r 12, 72) := by region
  have mode4 : readLE out3 (r 12) 4 = 2#64 := by
    have own := taken_part stateTaken stateWord
    have copy := step4.kept (strings.step.owned own)
      (fun g mem => freeCs g mem own)
      (List.forall_mem_singleton.mpr ((off belowPart).mono_right stateWord))
    exact (read_copied copy).trans mode2
  replace strings := strings.pop (us := []) step4 inside
    (fun t mem => List.forall_mem_singleton.mpr (by
      rw [List.nil_append, List.mem_singleton] at mem
      subst mem
      change Apart (r 2 - 3120#64 - 4272#64, 4272) (r 2 - 496#64, 32)
      region))
  have v2 := top3.trans w2
  have v18 := (kept3 18 (by decide)).trans w18
  replace regs : CleanupRegs r q3 := regs.after (by rv_keeps)
  clear w1 w2 w10 w18 call kept3 top3
  have u2 := regs.u2
  have code' := (connectBlocked_loaded (now.saved.code .connectBlock)).frozen
    (latest.trans still4)
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 312#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; exact v2
  have w10 : w 10 = r 2 - 496#64 := by
    subst regs'
    change r 2 + 18446744073709551120#64 = r 2 - 496#64
    bv_decide
  replace regs : CleanupRegs r w := regs.after (by
    clear u2 w1 w2 w10 v2 v18
    subst regs'
    rv_keeps)
  clear regs' u2 v2 v18
  have latest4 : Frozen p heap out3 := latest.trans still4
  have call := strings.dispose (w := w) (sp := r 2 - 3120#64) (cell := cell)
    (x := ⟨r 2 - 496#64, size, bs⟩) (List.mem_cons_self ..) rfl
    (now.saved.host.frozen latest4) (text.frozen (now.over.same.trans latest4)) tools.cover
    (by region) (owned belowPart)
    (show Owned p.readable p.writable 8 (r 2 - 496#64, 32) by region)
    (show Apart (r 2 - 3120#64 - 4272#64, 4272) (r 2 - 496#64, 32) by region)
    (by rw [w1]; decide) w2 w10
  refine leads_handed call now.saved.host.keep ?_
  rw [w1]
  rintro q4 out4 top4 kept4 - step5 still5
  have value5 : readLE out4 (r 2 - 3080#64) 8 = 0#64 := by
    have copy := step5.kept (strings.step.owned valueTaken)
      (fun g mem => freeBs g mem valueTaken)
      (belowOff (show Part (r 2 - 3080#64, 8) (connectStack r) by region) (by region))
    exact (read_copied copy).trans value4
  have mode5 : readLE out4 (r 12) 4 = 2#64 := by
    have own := taken_part stateTaken stateWord
    have copy := step5.kept (strings.step.owned own)
      (fun g mem => freeBs g mem own)
      (List.forall_mem_singleton.mpr ((off belowPart).mono_right stateWord))
    exact (read_copied copy).trans mode4
  replace strings := strings.pop (us := []) (vs := []) step5 inside (by simp)
  have regs' : CleanupRegs r q4 := regs.after (by rv_keeps)
  have parts : ∀ z ∈ [(r 2 - 496#64, 64), (r 12, 4), (r 2 - 19504#64, 16384),
      (r 2 - 3080#64, 8)], Early r (connectOutside r n) z :=
    List.forall_mem_cons.mpr ⟨early_locals
      (show Part (r 2 - 496#64, 64) (r 2 - 3040#64, 2920) by region) (by region),
      List.forall_mem_cons.mpr ⟨early_outside verdict_outside stateWord,
        List.forall_mem_cons.mpr ⟨early_calls
          (show Part (r 2 - 19504#64, 16384) (r 2 - 1051696#64, 1048600) by region),
          List.forall_mem_singleton.mpr
            (early_slots (show Part (r 2 - 3080#64, 8) (r 2 - 3088#64, 32) by region))⟩⟩⟩
  obtain ⟨-, done⟩ := now.beside strings.step (latest4.trans still5) parts
  have code5 : readLE out4 (r 12 + 4#64) 4 = 5#64 := by
    have word : Part (r 12 + 4#64, 4) (r 12, 72) := by region
    have copy := strings.step.copy (taken_part stateTaken word)
      (List.forall_mem_cons.mpr
        ⟨(off (show Part (r 2 - 496#64, 64) (connectStack r) by region)).mono_right word,
        List.forall_mem_cons.mpr ⟨show Apart (r 12, 4) (r 12 + 4#64, 4) by region,
          List.forall_mem_cons.mpr
            ⟨(off (show Part (r 2 - 19504#64, 16384) (connectStack r) by region)).mono_right word,
            List.forall_mem_singleton.mpr
              ((off (show Part (r 2 - 3080#64, 8) (connectStack r) by region)).mono_right word)⟩⟩⟩)
    exact (read_copied copy).trans rejected.result
  refine (leads_leave done.saved regs' site.link site.stack value5).mono ?_
  rintro fin ⟨back, top, kept, result, same⟩
  refine ⟨s.utxos, F', ⟨back, top, kept, result, same ▸ done.caches, _, ?_, same ▸ done.over⟩,
    same ▸ mode5, same ▸ code5⟩
  omega

/-- A rejection by `CheckBlock` ends the call. The function returns false. The state has the
rejection of `CheckBlock`, or an error if the code is the one for a damaged block. -/
theorem rejectBad (tools : EarlyTools B lib m) (extra : RejectTools p lib H m)
    (text : Linked p CoreBlockRV64.image m) {out : State} (bad : BadBlock site lib cell out)
    (all : ∃ k, V.room (r 14) m (k + total)) (few : CheckBlock.checkCost b + rejectRoom ≤ total) :
    Leads p lib out fun fin => ∃ code, CheckBlock.Blamed pow b (checkAsk r) code ∧
      (code ≠ 5#64 ∧ BlockRejected site total code fin ∨
        code = 5#64 ∧ BlockFatal site total code fin) := by
  obtain ⟨code, mid, blamed, caller, reached⟩ := bad
  obtain ⟨pc, u, heap⟩ := out
  obtain ⟨rfl, regs, ⟨u18, u19, u8⟩, rejected, value, F', now⟩ := reached
  have codes : code = 1#64 ∨ code = 4#64 ∨ code = 5#64 := by
    rcases blamed with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> simp
  by_cases five : code = 5#64
  · subst five
    exact (rejectMutated tools extra text regs u18 u19 rejected now all few).mono fun fin done =>
      ⟨_, blamed, .inr ⟨rfl, done⟩⟩
  · have other : code = 1#64 ∨ code = 4#64 :=
      codes.elim .inl fun h => h.elim .inr fun h => absurd h five
    exact (rejectPrinted tools extra text regs u8 u19 other rejected value now caller all few).mono
      fun fin done => ⟨_, blamed, .inl ⟨five, done⟩⟩

end BtcLean.Impl.ISA.RV64.Chain
