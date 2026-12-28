import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyCheck
import BtcLean.Impl.ISA.X86.Chain.Tip.FailParts

/-!
  # Core's `ConnectTip` on x86-64 tests whether there is a log

  Checked claims:
  * `leads_applyLogger`: the program takes the lock of the logger, tests whether there is a log and
    releases the lock.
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
  {fits : List Word → Word → Prop} {lang fs x y d e t code : Word}
  {c k z n ln lr : Nat} {m0 m mid : Memory} {r u : Nat → Word} {g : Flags} {i : Stage}
  {V W : ChainView} {R ts us nbs rbs : List (Word × Nat)} {f : TipPhase} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program takes the lock of the logger, tests whether there is a log and releases the lock. -/
theorem leads_applyLogger
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W (failOwn r nbs rbs) n mid)
    (regs : FailRegs r t u) (u0 : u 0 = T.logger) (enough : n + 2 * c ≤ applyRoom c z)
    (name : StringAt (user p) H (r 4 - 1256#64) ln nbs mid)
    (text : StringAt (user p) H (r 4 - 1224#64) lr rbs mid)
    (spilled : readLE mid (r 4 - 1424#64) 8 = r 4 - 1224#64)
    (next : ∀ q g' heap, FailRegs r t q → q 12 = u 12 → q 13 = u 13 → q 14 = u 14 →
      readLE heap (r 4 - 1424#64) 8 = r 4 - 1224#64 →
        StringAt (user p) H (r 4 - 1256#64) ln nbs heap →
          StringAt (user p) H (r 4 - 1224#64) lr rbs heap →
            ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W (failOwn r nbs rbs)
              (n + 2 * c) heap →
                Leads p lib ⟨coreAMD64ConnectTipBase + 706#64, q, g', heap, fs⟩ post ∧
                  Leads p lib ⟨coreAMD64ConnectTipBase + 1281#64, q, g', heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 632#64, u, g, mid, fs⟩ post := by
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  have ⟨u4, u5, u3, u15, df⟩ := regs
  have threads : RV64.Span (reads p) 16514432#64 8 := entry.threads.1.shown.read
  have many : readLE mid 16514432#64 8 ≠ 0#64 := by
    rw [entry.threads.1.first later 8 (Nat.le_refl 8)]
    exact entry.threads.2
  x_run code'
  rw [ite_eq_right many]
  x_run code'
  have ownLow : H.Owned mid (r 4 - 1480#64) 64 := state.owned (b := applyLow r) (by simp)
  have ownName : H.Owned mid (r 4 - 1256#64) 32 := state.owned (b := applyName r) (by simp)
  have ownText : H.Owned mid (r 4 - 1224#64) 32 := state.owned (b := applyReason r) (by simp)
  have state := state.store (a := r 4 + 18446744073709550184#64) (v := T.logger) (by simp)
    (by region) (by region)
  obtain ⟨saved, at_s⟩ : ∃ x, x = storeLE 8 mid (r 4 + 18446744073709550184#64) T.logger :=
    ⟨_, rfl⟩
  rw [← at_s] at state ⊢
  have stored : Changes [(r 4 - 1432#64, 8)] mid saved := by
    rw [at_s, show r 4 + 18446744073709550184#64 = r 4 - 1432#64 by bv_decide]
    exact changes_store (fun _ _ => rfl) .refl (.head _) _
  have kept1 : readLE saved (r 4 - 1432#64) 8 = T.logger := by
    rw [at_s, show r 4 + 18446744073709550184#64 = r 4 - 1432#64 by bv_decide]
    x_fact
  clear at_s
  replace spilled : readLE saved (r 4 - 1424#64) 8 = r 4 - 1224#64 :=
    (read_copied (changes_copy stored (List.forall_mem_singleton.mpr
      (show Apart (r 4 - 1432#64, 8) (r 4 - 1424#64, 8) by region)))).trans spilled
  have since : Since H [] [(r 4 - 1432#64, 8)] 0 mid saved :=
    .changes stored (List.forall_mem_singleton.mpr (used_part ownLow
      (show Part (r 4 - 1432#64, 8) (r 4 - 1480#64, 64) by region)))
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs saved :=
    name.since since ownName (List.forall_mem_singleton.mpr
      (show Apart (r 4 - 1432#64, 8) (r 4 - 1256#64, 32) by region))
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs saved :=
    text.since since ownText (List.forall_mem_singleton.mpr
      (show Apart (r 4 - 1432#64, 8) (r 4 - 1224#64, 32) by region))
  clear since stored ownLow ownName ownText
  refine leads_applyPush entry state (by simp) rfl fun out state pushed back used => ?_
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs out :=
    name.settled (used.copies (applyName r) (by simp))
      fun d j pos nonzero mem => used.blocks d j pos nonzero (by simp [mem])
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs out :=
    text.settled (used.copies (applyReason r) (by simp))
      fun d j pos nonzero mem => used.blocks d j pos nonzero (by simp [mem])
  replace kept1 : readLE out (r 4 - 1432#64) 8 = T.logger := by
    refine (read_copied (fun i lt => ?_)).trans kept1
    rw [show r 4 - 1432#64 = r 4 - 1480#64 + BitVec.ofNat 64 48 by bv_decide, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    exact pushed (48 + i) (by omega)
  replace spilled : readLE out (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    refine (read_copied (fun i lt => ?_)).trans spilled
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    exact pushed (56 + i) (by omega)
  clear pushed
  refine leads_applyBare entry (ret := coreAMD64ConnectTipBase + 657#64) state (by simp)
    (by x_fact) (by x_fact) back (by unfold Canonical; decide) (by omega)
    (fun _ _ _ ready => entry.logs.takes ready (by x_fact))
    fun q g' heap q4 saves forward copy free state still => ?_
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs heap :=
    name.settled (still.copies (applyName r) (by simp))
      fun d j pos nonzero mem => still.blocks d j pos nonzero (by simp [mem])
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs heap :=
    text.settled (still.copies (applyReason r) (by simp))
      fun d j pos nonzero mem => still.blocks d j pos nonzero (by simp [mem])
  replace kept1 : readLE heap (r 4 - 1432#64) 8 = T.logger := by
    refine (read_copied (fun i lt => ?_)).trans kept1
    rw [show r 4 - 1432#64 = r 4 - 1480#64 + BitVec.ofNat 64 48 by bv_decide, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    exact copy (48 + i) (by omega)
  replace spilled : readLE heap (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    refine (read_copied (fun i lt => ?_)).trans spilled
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    exact copy (56 + i) (by omega)
  clear copy
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have ⟨⟨_, _, _, run⟩, _⟩ := id state
  have ⟨one, two, three⟩ := entry.logs.fields run.run.node
  have oneShown : RV64.Span (reads p) (T.logger + 72#64) 1 := one.read
  have twoShown : RV64.Span (reads p) (T.logger + 176#64) 8 := two.read
  have threeShown : RV64.Span (reads p) (T.logger + 200#64) 2 := three.read
  have byte8 : RV64.Span (reads p) (T.logger + 200#64) 1 := by
    have := threeShown.field 0 1 (by omega)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have byte9 : RV64.Span (reads p) (T.logger + 201#64) 1 := by
    have := threeShown.field 1 1 (by omega)
    rwa [show T.logger + 200#64 + BitVec.ofNat 64 1 = T.logger + 201#64 by
      rw [BitVec.add_assoc]; rfl] at this
  have q4' : q 4 = r 4 - 1480#64 := q4
  have still32 : readLE heap 16514432#64 8 ≠ 0#64 := by
    rw [entry.threads.1.first later 8 (Nat.le_refl 8)]
    exact entry.threads.2
  have threads' : RV64.Span (reads p) 16514432#64 8 := threads
  x_run code'
  rw [ite_eq_left (show BitVec.setWidth 32 (q 0) = 0#32 from free)]
  have release : ∀ (start ret : Word) (v : Nat → Word) (h : Flags), v 4 = r 4 - 1480#64 →
      Forward v → v 7 = T.logger → Keeps [3, 5, 12, 13, 14, 15] v q →
      (start = coreAMD64ConnectTipBase + 701#64 ∧ ret = coreAMD64ConnectTipBase + 706#64 ∨
        start = coreAMD64ConnectTipBase + 3087#64 ∧ ret = coreAMD64ConnectTipBase + 3092#64) →
      (∀ w h' fin, w 4 = r 4 - 1480#64 → Keeps [3, 5, 12, 13, 14, 15] w q → Forward w →
        readLE fin (r 4 - 1424#64) 8 = r 4 - 1224#64 →
        StringAt (user p) H (r 4 - 1256#64) ln nbs fin →
        StringAt (user p) H (r 4 - 1224#64) lr rbs fin →
        ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W (failOwn r nbs rbs)
          (n + 2 * c) fin → Leads p lib ⟨ret, w, h', fin, fs⟩ post) →
      Leads p lib ⟨start, v, h, heap, fs⟩ post := by
    intro start ret v h v4 vf v7 same which goes
    rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      x_run code'
      refine leads_applyPush entry state (by simp) rfl fun out state pushed back used => ?_
      have name' : StringAt (user p) H (r 4 - 1256#64) ln nbs out :=
        name.settled (used.copies (applyName r) (by simp))
          fun d j pos nonzero mem => used.blocks d j pos nonzero (by simp [mem])
      have text' : StringAt (user p) H (r 4 - 1224#64) lr rbs out :=
        text.settled (used.copies (applyReason r) (by simp))
          fun d j pos nonzero mem => used.blocks d j pos nonzero (by simp [mem])
      have spilled' : readLE out (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
        refine (read_copied (fun i lt => ?_)).trans spilled
        rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide,
          BitVec.add_assoc, ← BitVec.ofNat_add]
        exact pushed (56 + i) (by omega)
    · refine leads_applyBare entry (ret := coreAMD64ConnectTipBase + 706#64) state (by simp)
        (by x_fact) (by x_fact) back (by unfold Canonical; decide) (by omega)
        (fun _ _ _ ready => entry.logs.leaves ready (by x_fact))
        fun w h' fin w4 saves2 forward2 copy2 _ state still2 => ?_
      refine goes w h' fin w4 (by x_keeps) forward2 ?_
        (name'.settled (still2.copies (applyName r) (by simp))
          fun d j pos nonzero mem => still2.blocks d j pos nonzero (by simp [mem]))
        (text'.settled (still2.copies (applyReason r) (by simp))
          fun d j pos nonzero mem => still2.blocks d j pos nonzero (by simp [mem]))
        (by rwa [show n + c + c = n + 2 * c by omega] at state)
      refine (read_copied (fun i lt => ?_)).trans spilled'
      rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide,
        BitVec.add_assoc, ← BitVec.ofNat_add]
      exact copy2 (56 + i) (by omega)
    · refine leads_applyBare entry (ret := coreAMD64ConnectTipBase + 3092#64) state (by simp)
        (by x_fact) (by x_fact) back (by unfold Canonical; decide) (by omega)
        (fun _ _ _ ready => entry.logs.leaves ready (by x_fact))
        fun w h' fin w4 saves2 forward2 copy2 _ state still2 => ?_
      refine goes w h' fin w4 (by x_keeps) forward2 ?_
        (name'.settled (still2.copies (applyName r) (by simp))
          fun d j pos nonzero mem => still2.blocks d j pos nonzero (by simp [mem]))
        (text'.settled (still2.copies (applyReason r) (by simp))
          fun d j pos nonzero mem => still2.blocks d j pos nonzero (by simp [mem]))
        (by rwa [show n + c + c = n + 2 * c by omega] at state)
      refine (read_copied (fun i lt => ?_)).trans spilled'
      rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide,
        BitVec.add_assoc, ← BitVec.ofNat_add]
      exact copy2 (56 + i) (by omega)
  have q5 : q 5 = r 4 - 8#64 := by x_fact
  have q3 : q 3 = t := by x_fact
  have q15 : q 15 = r 4 - 520#64 := by x_fact
  have done : (∀ w h' fin, w 4 = r 4 - 1480#64 → Keeps [3, 5, 12, 13, 14, 15] w q → Forward w →
      readLE fin (r 4 - 1424#64) 8 = r 4 - 1224#64 →
      StringAt (user p) H (r 4 - 1256#64) ln nbs fin →
      StringAt (user p) H (r 4 - 1224#64) lr rbs fin →
      ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W (failOwn r nbs rbs) (n + 2 * c)
        fin → Leads p lib ⟨coreAMD64ConnectTipBase + 706#64, w, h', fin, fs⟩ post) ∧
      (∀ w h' fin, w 4 = r 4 - 1480#64 → Keeps [3, 5, 12, 13, 14, 15] w q → Forward w →
      readLE fin (r 4 - 1424#64) 8 = r 4 - 1224#64 →
      StringAt (user p) H (r 4 - 1256#64) ln nbs fin →
      StringAt (user p) H (r 4 - 1224#64) lr rbs fin →
      ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W (failOwn r nbs rbs) (n + 2 * c)
        fin → Leads p lib ⟨coreAMD64ConnectTipBase + 3092#64, w, h', fin, fs⟩ post) := by
    constructor
    all_goals
      intro w h' fin w4 same forward spilled2 name2 text2 state2
      have ⟨_, later⟩ := state2.base entry.ready.later
      have code' := (entry.act.frozen later) .connectTip
      have both := next w h' fin ⟨w4, by x_fact, by x_fact, by x_fact, forward⟩ (by x_fact)
        (by x_fact) (by x_fact) spilled2 name2 text2 state2
    · exact both.1
    · x_run code' 1281
      exact both.2
  have print : ∀ (v : Nat → Word) (h : Flags), v 4 = r 4 - 1480#64 → Forward v →
      v 7 = T.logger → Keeps [3, 5, 12, 13, 14, 15] v q →
      Leads p lib ⟨coreAMD64ConnectTipBase + 691#64, v, h, heap, fs⟩ post := by
    intro v h v4 vf v7 same
    x_run code'
    rw [ite_eq_right still32]
    exact release _ (coreAMD64ConnectTipBase + 706#64) _ _ (by x_fact) (by x_fact) (by x_fact)
      (by x_keeps) (.inl ⟨rfl, rfl⟩) done.1
  x_run code'
  by_cases first : BitVec.setWidth 8 (readLE heap (T.logger + 72#64) 1) = 0#8
  swap
  · rw [ite_eq_right first]
    exact print _ _ (by x_fact) (by x_fact) (by x_fact) (by x_keeps)
  rw [ite_eq_left first]
  x_run code'
  by_cases second : BitVec.setWidth 8 (readLE heap (T.logger + 200#64) 1) = 0#8
  swap
  · rw [ite_eq_right second]
    exact print _ _ (by x_fact) (by x_fact) (by x_fact) (by x_keeps)
  rw [ite_eq_left second]
  x_run code'
  by_cases third : BitVec.setWidth 8 (readLE heap (T.logger + 201#64) 1) = 0#8
  swap
  · rw [ite_eq_right third]
    exact print _ _ (by x_fact) (by x_fact) (by x_fact) (by x_keeps)
  rw [ite_eq_left third]
  x_run code'
  by_cases fourth : readLE heap (T.logger + 176#64) 8 = T.logger + 176#64
  swap
  · rw [ite_eq_right fourth]
    exact print _ _ (by x_fact) (by x_fact) (by x_fact) (by x_keeps)
  rw [ite_eq_left fourth]
  x_run code'
  rw [ite_eq_right still32]
  exact release _ (coreAMD64ConnectTipBase + 3092#64) _ _ (by x_fact) (by x_fact) (by x_fact)
    (by x_keeps) (.inr ⟨rfl, rfl⟩) done.2

end BtcLean.Impl.ISA.X86.Chain
