import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyCheck
import BtcLean.Impl.ISA.X86.Chain.Tip.FailParts

/-!
  # The reason of the failure in Core's `ConnectTip` on x86-64

  Checked claims:
  * `leads_applyReason`: the program writes the verdict and the hash of the block as strings and
    gets the logger.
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
  {fits : List Word → Word → Prop} {lang fs x y d e b t code : Word}
  {c k z n : Nat} {m0 m mid : Memory} {r u : Nat → Word} {g : Flags} {i : Stage}
  {V W : ChainView} {R ts us : List (Word × Nat)} {f : TipPhase} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program writes the verdict and the hash of the block as strings and gets the logger. -/
theorem leads_applyReason
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W (applyRest r) n mid)
    (kept : ApplyKept K T r e b t u mid) (u4 : u 4 = r 4 - 1480#64)
    (u15 : u 15 = (applyView r).1) (enough : n + 3 * c ≤ applyRoom c z)
    (next : ∀ q g' heap us' ln nbs lr rbs, FailRegs r t q → q 0 = T.logger →
      q 12 = 14#64 → q 13 = 12675033#64 → q 14 = r 4 - 1256#64 →
        readLE heap (r 4 - 1424#64) 8 = r 4 - 1224#64 →
          StringAt (user p) H (r 4 - 1256#64) ln nbs heap →
            StringAt (user p) H (r 4 - 1224#64) lr rbs heap →
              ApplyState p lib H C K T fs r m V R ts i 1#64 code us' f W (failOwn r nbs rbs)
                (n + 3 * c) heap →
                  Leads p lib ⟨coreAMD64ConnectTipBase + 632#64, q, g', heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 531#64, u, g, mid, fs⟩ post := by
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  have frame := kept.frame
  have entry12 := kept.entry
  have verdict := kept.verdict
  have df := kept.forward
  have count := kept.count
  x_run code'
  have state := state.store (a := r 4 + 18446744073709550192#64)
    (v := r 4 + 18446744073709550392#64) (by simp) (by region) (by region)
  obtain ⟨saved, at_s⟩ : ∃ x, x = storeLE 8 mid (r 4 + 18446744073709550192#64)
      (r 4 + 18446744073709550392#64) := ⟨_, rfl⟩
  rw [← at_s] at state ⊢
  have spilled : readLE saved (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    rw [at_s, show r 4 + 18446744073709550192#64 = r 4 - 1424#64 by bv_decide,
      show r 4 + 18446744073709550392#64 = r 4 - 1224#64 by bv_decide]
    x_fact
  clear at_s
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyJudge (X := [applyReason r])
    (rest := [applyLow r, (r 4 - 1416#64, 128), applyHash r, applyName r, applyText r,
      applyCopy r, (r 4 - 1128#64, 128), applyHead r, applyList r, (r 4 - 912#64, 8),
      applyStream r, (r 4 - 528#64, 8), (r 4 - 1048568#64, 2608)])
    (found := fun f' _ E mode' code'' heap => ∃ lr rbs, E = applyReason r :: rbs ∧
      StringAt (user p) H (r 4 - 1224#64) lr rbs heap ∧ f' = f ∧ mode' = 1#64 ∧ code'' = code)
    entry state (by fail_perm) (by simp) (by x_fact) (by x_fact) back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready reason =>
      entry.logs.reasons ready (by region) reason (by x_fact) (by x_fact))
    (fun _ _ _ _ ⟨rfl, lr, rbs, us', form, text, reason, apart⟩ =>
      ⟨_, us', 1#64, code, form, reason, apart, lr, rbs, rfl, text, rfl, rfl, rfl⟩)
    fun _ q g' E us' _ _ heap q4 saves forward copy ⟨lr, rbs, form, text, phase, modes, codes⟩
      judged still => ?_
  subst form phase modes codes
  have ⟨_, later⟩ := judged.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  replace spilled : readLE heap (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    refine (read_copied (fun i lt => ?_)).trans spilled
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    exact (copy (56 + i) (by omega)).trans (pushed (56 + i) (by omega))
  clear copy pushed
  have ⟨⟨_, _, _, run⟩, _⟩ := id judged
  obtain ⟨one, a, hashed, real, shown, _⟩ := entry.calls.hashes run.run.node entry.known
  have entryShown := one
  have half : RV64.Span (reads p) a 16 := by
    have := shown.read.field 0 16 (by omega)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have other : RV64.Span (reads p) (a + 16#64) 16 := shown.read.field 16 16 (by omega)
  have q12 : q 12 = e := by x_fact
  have q4' : q 4 = r 4 - 1480#64 := q4
  x_run code'
  rw [ite_eq_right real]
  x_run code'
  obtain ⟨kept', at_k⟩ : ∃ x, x = storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 heap
      (r 4 + 18446744073709550328#64) (readLE heap a 8))
      (r 4 + 18446744073709550336#64) (readLE heap (a + 8#64) 8))
      (r 4 + 18446744073709550344#64) (readLE (storeLE 8 (storeLE 8 heap
        (r 4 + 18446744073709550328#64) (readLE heap a 8))
        (r 4 + 18446744073709550336#64) (readLE heap (a + 8#64) 8)) (a + 16#64) 8))
      (r 4 + 18446744073709550352#64) (readLE (storeLE 8 (storeLE 8 heap
        (r 4 + 18446744073709550328#64) (readLE heap a 8))
        (r 4 + 18446744073709550336#64) (readLE heap (a + 8#64) 8)) (a + 24#64) 8) := ⟨_, rfl⟩
  rw [← at_k]
  have hashed' : Changes [(r 4 - 1288#64, 32)] heap kept' := by
    rw [at_k, show r 4 + 18446744073709550328#64 = r 4 - 1288#64 by bv_decide,
      show r 4 + 18446744073709550336#64 = r 4 - 1288#64 + 8#64 by bv_decide,
      show r 4 + 18446744073709550344#64 = r 4 - 1288#64 + 16#64 by bv_decide,
      show r 4 + 18446744073709550352#64 = r 4 - 1288#64 + 24#64 by bv_decide]
    exact changes_store (changes_store (changes_store (changes_store (fun _ _ => rfl)
      (by region) (.head _) _) (by region) (.head _) _) (by region) (.head _) _)
      (by region) (.head _) _
  replace spilled : readLE kept' (r 4 - 1424#64) 8 = r 4 - 1224#64 :=
    (read_copied (changes_copy hashed' (List.forall_mem_singleton.mpr
      (show Apart (r 4 - 1288#64, 32) (r 4 - 1424#64, 8) by region)))).trans spilled
  clear at_k
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs kept' :=
    text.since (.changes hashed' (List.forall_mem_singleton.mpr
        (used_part (judged.owned (b := applyHash r) (by simp))
          (show Part (r 4 - 1288#64, 32) (applyHash r) from .refl))))
      (judged.owned (b := applyReason r) (by simp)) (List.forall_mem_singleton.mpr
        (show Apart (r 4 - 1288#64, 32) (r 4 - 1224#64, 32) by region))
  have state := judged.stored hashed' (List.forall_mem_singleton.mpr
    ⟨(show Owned (reads p) (writes p) 8 (r 4 - 1288#64, 32) by region).write, applyHash r,
      by simp, .refl⟩)
  refine leads_applyPush entry state (by simp) rfl fun out state pushed back used => ?_
  refine leads_applyCall (X := [applyHash r, applyName r])
    (rest := [applyLow r, (r 4 - 1416#64, 128), applyText r, applyCopy r, (r 4 - 1128#64, 128),
      applyHead r, applyList r, (r 4 - 912#64, 8), applyStream r, (r 4 - 528#64, 8),
      (r 4 - 1048568#64, 2608)] ++ applyReason r :: rbs)
    entry (ret := coreAMD64ConnectTipBase + 614#64) state (by fail_perm) (by simp) (by x_fact)
      (by x_fact) back (by unfold Canonical; decide) (by omega)
      (fun _ _ _ ready => entry.logs.texts ready (by region) (by region) (by x_fact) (by x_fact))
      (fun _ _ _ _ ⟨_, _, _, _, _, apart⟩ => apart)
      fun f' q2 g2 E out2 q24 saves2 forward2 copy2 result named still => ?_
  obtain ⟨phase, ln, nbs, rfl, name, _⟩ := result
  subst phase
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs out2 :=
    (text.settled (used.copies (applyReason r) (by simp))
        fun d j pos nonzero mem => used.blocks d j pos nonzero (by simp [mem])).settled
      (still.copies (applyReason r) (by simp))
        fun d j pos nonzero mem => still.blocks d j pos nonzero (by simp [mem])
  replace spilled : readLE out2 (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    refine (read_copied (fun i lt => ?_)).trans spilled
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    exact (copy2 (56 + i) (by omega)).trans (pushed (56 + i) (by omega))
  clear copy2 pushed
  have ⟨_, later⟩ := named.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  x_run code'
  refine leads_applyPush entry named (by simp) rfl fun out3 state pushed back used => ?_
  refine leads_applyBare entry (ret := coreAMD64ConnectTipBase + 632#64) state (by simp)
    (by x_fact) (by x_fact) back (by unfold Canonical; decide) (by omega)
    (fun _ _ _ ready => entry.calls.log ready)
    fun q3 g3 out4 q34 saves3 forward3 copy3 found logged still => ?_
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs out4 :=
    (name.settled (used.copies (applyName r) (by simp))
        fun d j pos nonzero mem => used.blocks d j pos nonzero (by simp [mem])).settled
      (still.copies (applyName r) (by simp))
        fun d j pos nonzero mem => still.blocks d j pos nonzero (by simp [mem])
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs out4 :=
    (text.settled (used.copies (applyReason r) (by simp))
        fun d j pos nonzero mem => used.blocks d j pos nonzero (by simp [mem])).settled
      (still.copies (applyReason r) (by simp))
        fun d j pos nonzero mem => still.blocks d j pos nonzero (by simp [mem])
  replace spilled : readLE out4 (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    refine (read_copied (fun i lt => ?_)).trans spilled
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    exact (copy3 (56 + i) (by omega)).trans (pushed (56 + i) (by omega))
  refine next q3 g3 out4 us' ln nbs lr rbs ⟨q34, by x_fact, by x_fact, by x_fact, forward3⟩ found
    (by x_fact) (by x_fact) (by x_fact) spilled name text ?_
  rw [show n + 3 * c = n + c + c + c by omega]
  exact logged.perm (by fail_perm)

end BtcLean.Impl.ISA.X86.Chain
