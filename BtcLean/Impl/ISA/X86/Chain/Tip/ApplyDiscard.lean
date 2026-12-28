import BtcLean.Impl.ISA.RV64.Parse.CopyWord
import BtcLean.Impl.ISA.X86.Chain.StringDispose
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyCheck
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyLend
import BtcLean.Impl.ISA.X86.Chain.Tip.FailParts

/-!
  # The two strings of a rejected block in Core's `ConnectTip` on x86-64

  Checked claims:
  * `leads_applyDispose`: `_M_dispose` returns the block of a string of the program.
  * `leads_applyDiscard`: the program returns the blocks of the hash of the block and of the
    reason why it was rejected.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady ApplyCalls TipRun TipState TipReady
  TipTurns TipDoes
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang fs x y d e t code ret a : Word}
  {c k z n s ln lr : Nat} {m0 m mid : Memory} {r u : Nat → Word} {g : Flags} {i : Stage}
  {V W : ChainView} {R ts us bs nbs rbs rest : List (Word × Nat)} {f : TipPhase}
  {post : State → Prop}

/-- The description survives the return of blocks of the program. -/
private theorem ApplyState.gone {X S : List (Word × Nat)} {heap : Memory}
    (state : ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W (X ++ rest) n mid)
    (step : Since H X S 0 mid heap) (same : Frozen (user p) mid heap) (some : ∀ b ∈ X, 0 < b.2)
    (inside : ∀ q ∈ S, Part q (applyDeep r)) :
    ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W rest n heap ∧
      RangesKept H rest mid heap := by
  obtain ⟨⟨V', R', calm, run⟩, reason⟩ := state
  rw [List.append_assoc] at run
  have settled := run.still (as := []) (X := X) (bs := rest ++ verdictParts T.verdict us) step
    some fun q mem => .inl (inside q mem)
  have next := run.release (as := []) (X := X) (bs := rest ++ verdictParts T.verdict us) step
    same some fun q mem => .inl (inside q mem)
  exact ⟨⟨⟨V', R', calm, next⟩, reason.settled (settled.mono fun q mem =>
    List.mem_append_right _ mem)⟩, settled.mono fun q mem => List.mem_append_left _ mem⟩

set_option maxRecDepth 65536 in
/-- `_M_dispose` returns the block of the string at `a`, which the program owns. -/
theorem leads_applyDispose
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W (bs ++ rest) n mid)
    (u4 : u 4 = r 4 - 1488#64) (df : Forward u) (u7 : u 7 = a)
    (back : readLE mid (r 4 - 1488#64) 8 = ret) (link : Canonical ret)
    (object : Owned (reads p) (writes p) 8 (a, 32))
    (above : Apart (r 4 - 5592#64, 4112) (a, 32)) (string : StringAt (user p) H a s bs mid)
    (next : ∀ q g' heap, q 4 = r 4 - 1480#64 → Keeps [3, 5, 12, 13, 14, 15] q u → Forward q →
      ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W rest n heap →
        RangesKept H rest mid heap → Leads p lib ⟨ret, q, g', heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64StringDisposeBase, u, g, mid, fs⟩ post := by
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  have ⟨kept, later⟩ := state.base entry.ready.later
  have host := kept.1
  have ⟨_, _, keep, _, _⟩ := id host
  have deep : H.Owned mid (applyDeep r).1 (applyDeep r).2 := by
    have ⟨⟨_, _, _, run⟩, _⟩ := id state
    exact run.run.node.owned _ (.head _)
  have below : Part (u 4 - 4104#64, 4104) (applyDeep r) := by
    rw [u4]
    region
  have dispose := leads_dispose (p := p) (lib := lib) (H := H) (fs := fs) (r := u) (f := g)
    (m := mid) (n := s) (bs := bs) host (entry.text.frozen later) entry.cover.heaps
    (by rw [u4, back]; exact link) df (by rw [u4]; region) (by rw [u4]; region)
    (by rw [u7]; exact object.toShown)
    (used_part deep below)
    (by
      rw [u4, u7, show r 4 - 1488#64 - 4104#64 = r 4 - 5592#64 by bv_decide]
      exact above)
    (by rw [u7]; exact string)
  refine leads_handed dispose keep fun q g' heap q4 saves forward _ since same => ?_
  have some : ∀ b ∈ bs, 0 < b.2 := by
    obtain ⟨_, _, _, ⟨none, _, _⟩ | ⟨cap, one, _⟩⟩ := string
    · subst none
      exact fun b mem => absurd mem List.not_mem_nil
    · subst one
      exact List.forall_mem_singleton.mpr (Nat.succ_pos cap)
  obtain ⟨state, still⟩ := state.gone since same some (List.forall_mem_singleton.mpr below)
  rw [u4, back]
  exact next q g' heap (by rw [q4, u4]; bv_decide) saves forward state still

set_option maxRecDepth 65536 in
/-- The program returns the blocks of the hash of the block and of the reason. -/
theorem leads_applyDiscard
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W (failOwn r nbs rbs) n mid)
    (regs : FailRegs r t u) (u14 : u 14 = r 4 - 1256#64)
    (spilled : readLE mid (r 4 - 1424#64) 8 = r 4 - 1224#64)
    (name : StringAt (user p) H (r 4 - 1256#64) ln nbs mid)
    (text : StringAt (user p) H (r 4 - 1224#64) lr rbs mid)
    (next : ∀ q g' heap, FailRegs r t q →
      ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W (applyRest r) n heap →
        Leads p lib ⟨coreAMD64ConnectTipBase + 1301#64, q, g', heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 1281#64, u, g, mid, fs⟩ post := by
  have ⟨u4, u5, u3, u15, df⟩ := regs
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  x_run code'
  refine leads_applyPush entry state (by simp [failOwn, failRest]) rfl
    fun out ready pushed back used => ?_
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs out :=
    name.settled (used.copies (applyName r) (by simp [failOwn]))
      fun d j pos nonzero mem => used.blocks d j pos nonzero (by simp [failOwn, mem])
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs out :=
    text.settled (used.copies (applyReason r) (by simp [failOwn]))
      fun d j pos nonzero mem => used.blocks d j pos nonzero (by simp [failOwn, mem])
  replace spilled : readLE out (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide] at spilled ⊢
    refine (read_copied (fun i lt => ?_)).trans spilled
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact pushed (56 + i) (by omega)
  clear pushed used
  replace ready := ready.perm (as := nbs ++ (applyName r :: applyReason r :: rbs ++ failRest r))
    (by
      dsimp only [failOwn]
      fail_perm)
  refine leads_applyDispose (a := r 4 - 1256#64) (s := ln) (bs := nbs)
    (rest := applyName r :: applyReason r :: rbs ++ failRest r) entry ready (by x_fact)
    (by x_fact) (by x_fact) back (by unfold Canonical; decide) (by region) (by region) name
    fun q1 g1 heap1 q14_ saves1 forward1 state1 still1 => ?_
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs heap1 :=
    text.settled (still1.copies (applyReason r) (by simp))
      fun d j pos nonzero mem => still1.blocks d j pos nonzero (by simp [mem])
  replace spilled : readLE heap1 (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide] at spilled ⊢
    refine (read_copied (fun i lt => ?_)).trans spilled
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact still1.copies (applyLow r) (by simp [failRest]) (56 + i) (show 56 + i < 64 by omega)
  have ⟨_, later⟩ := state1.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have q15_ : q1 5 = r 4 - 8#64 := by x_fact
  x_run code'
  refine leads_applyPush entry state1 (by simp [failRest]) rfl
    fun out2 ready2 pushed2 back2 used2 => ?_
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs out2 :=
    text.settled (used2.copies (applyReason r) (by simp))
      fun d j pos nonzero mem => used2.blocks d j pos nonzero (by simp [mem])
  replace ready2 := ready2.perm (as := rbs ++ (applyName r :: applyReason r :: failRest r))
    (by
      dsimp only [failRest]
      fail_perm)
  refine leads_applyDispose (a := r 4 - 1224#64) (s := lr) (bs := rbs)
    (rest := applyName r :: applyReason r :: failRest r) entry ready2 (by x_fact) (by x_fact)
    (by x_fact) back2 (by unfold Canonical; decide) (by region) (by region) text
    fun q2 g2 heap2 q24 saves2 forward2 state2 _ => ?_
  refine next q2 g2 heap2 ⟨q24, by x_fact, by x_fact, by x_fact, forward2⟩ ?_
  exact state2.perm (by
    dsimp only [failRest, applyRest]
    fail_perm)

end BtcLean.Impl.ISA.X86.Chain
