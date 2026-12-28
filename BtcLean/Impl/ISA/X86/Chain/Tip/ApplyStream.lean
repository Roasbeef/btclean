import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyCheck
import BtcLean.Impl.ISA.X86.Chain.Tip.FailParts

/-!
  # The message about an invalid block in Core's `ConnectTip` on x86-64

  Checked claims:
  * `leads_applyStream`: the program writes the message into a stream and copies its string.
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

/-- A stream survives a step that leaves its object alone. -/
private theorem stream_since {s : Word} {sbs S : List (Word × Nat)} {heap : Memory}
    (h : StreamAt (user p) H lang s sbs mid) (step : Since H [] S 0 mid heap)
    (own : H.Owned mid s 376) (gap : ∀ q ∈ S, Apart q (s, 376)) :
    StreamAt (user p) H lang s sbs heap := by
  have copy : Copy mid heap s s 376 :=
    (step.settled (D := [(s, 376)]) (by simp) (List.forall_mem_singleton.mpr own)
      (List.forall_mem_singleton.mpr gap)).copies _ (.head _)
  obtain ⟨⟨n, text⟩, voice, ⟨one, two, three⟩, apart⟩ := h
  have part : Part (s + 80#64, 32) (s, 376) :=
    .at_ (s := (s, 376)) 80#64 32 (Nat.le_of_ble_eq_true rfl)
  exact ⟨⟨n, text.since step (used_part own part) fun q mem => (gap q mem).mono_right part⟩,
    by x_fact, ⟨by x_fact, by x_fact, by x_fact⟩, apart⟩

/-- A stream survives a call that keeps its object and its block. -/
private theorem stream_settled {s : Word} {sbs : List (Word × Nat)} {heap : Memory}
    (h : StreamAt (user p) H lang s sbs mid) (copy : Copy mid heap s s 376)
    (blocks : ∀ d k, 0 < k → d ≠ 0#64 → (d, k) ∈ sbs → H.block mid d k → H.block heap d k) :
    StreamAt (user p) H lang s sbs heap := by
  obtain ⟨⟨n, text⟩, voice, ⟨one, two, three⟩, apart⟩ := h
  have inner : Copy mid heap (s + 80#64) (s + 80#64) 32 := fun i lt => by
    have := copy (80 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  exact ⟨⟨n, text.settled inner blocks⟩, by x_fact, ⟨by x_fact, by x_fact, by x_fact⟩, apart⟩

set_option maxRecDepth 65536 in
/-- The program writes the message into a stream and copies its string. -/
theorem leads_applyStream
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W (failOwn r nbs rbs) n mid)
    (regs : FailRegs r t u) (u12 : u 12 = 14#64) (u13 : u 13 = 12675033#64)
    (u14 : u 14 = r 4 - 1256#64)
    (spilled : readLE mid (r 4 - 1424#64) 8 = r 4 - 1224#64)
    (name : StringAt (user p) H (r 4 - 1256#64) ln nbs mid)
    (text : StringAt (user p) H (r 4 - 1224#64) lr rbs mid) (enough : n + 3 * c ≤ applyRoom c z)
    (next : ∀ q g' heap cn cs sbs, FailRegs r t q → q 12 = 14#64 → q 13 = 12675033#64 →
      q 14 = r 4 - 1256#64 → readLE heap (r 4 - 1448#64) 8 = r 4 - 1160#64 →
        readLE heap (r 4 - 1440#64) 8 = r 4 - 1176#64 →
          readLE heap (r 4 - 1424#64) 8 = r 4 - 1224#64 →
          StringAt (user p) H (r 4 - 1160#64) cn cs heap →
            StreamAt (user p) H lang (r 4 - 904#64) sbs heap →
              StringAt (user p) H (r 4 - 1192#64) 0 [] heap →
                StringAt (user p) H (r 4 - 1256#64) ln nbs heap →
                  StringAt (user p) H (r 4 - 1224#64) lr rbs heap →
                    ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W
                      (formOwn r cs sbs nbs rbs) (n + 3 * c) heap →
                        Leads p lib ⟨coreAMD64ConnectTipBase + 956#64, q, g', heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 706#64, u, g, mid, fs⟩ post := by
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  have ⟨u4, u5, u3, u15, df⟩ := regs
  x_run code' 762
  obtain ⟨emptied, at_e⟩ : ∃ x, x = storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 1 mid
      (r 4 + 18446744073709550440#64) 0#64) (r 4 + 18446744073709550176#64)
      (r 4 + 18446744073709550440#64)) (r 4 + 18446744073709550424#64)
      (r 4 + 18446744073709550440#64)) (r 4 + 18446744073709550184#64)
      (r 4 + 18446744073709550712#64)) (r 4 + 18446744073709550432#64) 0#64 := ⟨_, rfl⟩
  rw [← at_e]
  simp only [show r 4 + 18446744073709550440#64 = r 4 - 1176#64 by bv_decide,
    show r 4 + 18446744073709550176#64 = r 4 - 1440#64 by bv_decide,
    show r 4 + 18446744073709550424#64 = r 4 - 1192#64 by bv_decide,
    show r 4 + 18446744073709550184#64 = r 4 - 1432#64 by bv_decide,
    show r 4 + 18446744073709550432#64 = r 4 - 1184#64 by bv_decide,
    show r 4 + 18446744073709550712#64 = r 4 - 904#64 by bv_decide] at at_e ⊢
  have stored : Changes [(r 4 - 1192#64, 32), (r 4 - 1440#64, 16)] mid emptied := by
    rw [at_e]
    exact changes_store (changes_store (changes_store (changes_store (changes_store
      (fun _ _ => rfl)
      (show Part (r 4 - 1176#64, 1) (r 4 - 1192#64, 32) by region) (.head _) _)
      (show Part (r 4 - 1440#64, 8) (r 4 - 1440#64, 16) by region) (.tail _ (.head _)) _)
      (show Part (r 4 - 1192#64, 8) (r 4 - 1192#64, 32) by region) (.head _) _)
      (show Part (r 4 - 1432#64, 8) (r 4 - 1440#64, 16) by region) (.tail _ (.head _)) _)
      (show Part (r 4 - 1184#64, 8) (r 4 - 1192#64, 32) by region) (.head _) _
  have sso : readLE emptied (r 4 - 1440#64) 8 = r 4 - 1176#64 := by
    rw [at_e]
    x_fact
  have held : readLE emptied (r 4 - 1432#64) 8 = r 4 - 904#64 := by
    rw [at_e]
    x_fact
  have empty : StringAt (user p) H (r 4 - 1192#64) 0 [] emptied := by
    have size : readLE emptied (r 4 - 1192#64 + 8#64) 8 = 0#64 := by
      rw [at_e, show r 4 - 1192#64 + 8#64 = r 4 - 1184#64 by bv_decide]
      x_fact
    have pointer : readLE emptied (r 4 - 1192#64) 8 = r 4 - 1192#64 + 16#64 := by
      rw [at_e, show r 4 - 1192#64 + 16#64 = r 4 - 1176#64 by bv_decide]
      x_fact
    exact ⟨by rw [size], r 4 - 1192#64 + 16#64, pointer, .inl ⟨rfl, by omega, rfl⟩⟩
  clear at_e
  have ownLow : H.Owned mid (r 4 - 1480#64) 64 := state.owned (b := applyLow r) (by simp)
  have ownText : H.Owned mid (r 4 - 1192#64) 32 := state.owned (b := applyText r) (by simp)
  have since : Since H [] [(r 4 - 1192#64, 32), (r 4 - 1440#64, 16)] 0 mid emptied := by
    refine .changes stored ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨ownText, used_part ownLow
      (show Part (r 4 - 1440#64, 16) (r 4 - 1480#64, 64) by region)⟩
  have gap (q : Word × Nat) (one : Apart (r 4 - 1192#64, 32) q)
      (two : Apart (r 4 - 1440#64, 16) q) :
      ∀ s ∈ [(r 4 - 1192#64, 32), (r 4 - 1440#64, 16)], Apart s q := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨one, two⟩
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs emptied :=
    name.since since (state.owned (b := applyName r) (by simp))
      (gap _ (by region) (by region))
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs emptied :=
    text.since since (state.owned (b := applyReason r) (by simp))
      (gap _ (by region) (by region))
  replace spilled : readLE emptied (r 4 - 1424#64) 8 = r 4 - 1224#64 :=
    (read_copied (changes_copy stored (gap (r 4 - 1424#64, 8) (by region) (by region)))).trans
      spilled
  replace state := state.stored stored (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨(show Owned (reads p) (writes p) 8 (r 4 - 1192#64, 32) by region).write,
      applyText r, by simp, .refl⟩,
      (show Owned (reads p) (writes p) 8 (r 4 - 1440#64, 16) by region).write, applyLow r,
      by simp, by region⟩)
  clear since stored ownLow ownText
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  x_run code'
  refine leads_applyPush entry state (by simp) rfl fun out state pushed back used => ?_
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs out :=
    name.settled (used.copies (applyName r) (by simp))
      fun d j pos nonzero mem => used.blocks d j pos nonzero (by simp [mem])
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs out :=
    text.settled (used.copies (applyReason r) (by simp))
      fun d j pos nonzero mem => used.blocks d j pos nonzero (by simp [mem])
  replace empty : StringAt (user p) H (r 4 - 1192#64) 0 [] out :=
    empty.settled (used.copies (applyText r) (by simp))
      fun _ _ _ _ mem => absurd mem (List.not_mem_nil)
  have carry (a : Nat) (fit : a ≤ 56) :
      readLE out (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 =
        readLE emptied (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 :=
    read_copied fun i lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact pushed (a + i) (by omega)
  replace spilled : readLE out (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide] at spilled ⊢
    exact (carry 56 (by omega)).trans spilled
  replace sso : readLE out (r 4 - 1440#64) 8 = r 4 - 1176#64 := by
    rw [show r 4 - 1440#64 = r 4 - 1480#64 + BitVec.ofNat 64 40 by bv_decide] at sso ⊢
    exact (carry 40 (by omega)).trans sso
  replace held : readLE out (r 4 - 1432#64) 8 = r 4 - 904#64 := by
    rw [show r 4 - 1432#64 = r 4 - 1480#64 + BitVec.ofNat 64 48 by bv_decide] at held ⊢
    exact (carry 48 (by omega)).trans held
  clear pushed carry
  refine leads_applyCall (X := [applyStream r])
    (rest := (applyName r :: nbs) ++ (applyReason r :: rbs) ++
      [applyHash r, applyLow r, (r 4 - 1416#64, 128), applyText r, applyCopy r,
        (r 4 - 1128#64, 128), applyHead r, applyList r, (r 4 - 912#64, 8),
        (r 4 - 528#64, 8), (r 4 - 1048568#64, 2608)])
    entry (ret := coreAMD64ConnectTipBase + 767#64) state (by fail_perm) (by simp) (by x_fact)
      (by x_fact) back (by unfold Canonical; decide) (by omega)
      (fun _ _ _ ready => entry.logs.streams ready (by region) (by x_fact))
      (fun _ _ _ _ h => by
        obtain ⟨_, bs, form, stream⟩ := h
        exact form ▸ stream.apart)
      fun fa q g2 E heap q4 saves forward copy result built still => ?_
  obtain ⟨phase, sbs, rfl, stream⟩ := result
  subst phase
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs heap :=
    name.settled (still.copies (applyName r) (by simp))
      fun d j pos nonzero mem => still.blocks d j pos nonzero (by simp [mem])
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs heap :=
    text.settled (still.copies (applyReason r) (by simp))
      fun d j pos nonzero mem => still.blocks d j pos nonzero (by simp [mem])
  replace empty : StringAt (user p) H (r 4 - 1192#64) 0 [] heap :=
    empty.settled (still.copies (applyText r) (by simp))
      fun _ _ _ _ mem => absurd mem (List.not_mem_nil)
  have carry (a : Nat) (fit : a ≤ 56) :
      readLE heap (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 =
        readLE out (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 :=
    read_copied fun i lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact copy (a + i) (by omega)
  replace spilled : readLE heap (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide] at spilled ⊢
    exact (carry 56 (by omega)).trans spilled
  replace sso : readLE heap (r 4 - 1440#64) 8 = r 4 - 1176#64 := by
    rw [show r 4 - 1440#64 = r 4 - 1480#64 + BitVec.ofNat 64 40 by bv_decide] at sso ⊢
    exact (carry 40 (by omega)).trans sso
  replace held : readLE heap (r 4 - 1432#64) 8 = r 4 - 904#64 := by
    rw [show r 4 - 1432#64 = r 4 - 1480#64 + BitVec.ofNat 64 48 by bv_decide] at held ⊢
    exact (carry 48 (by omega)).trans held
  clear copy carry
  have ⟨_, later⟩ := built.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  x_run code' 922
  have low (a b : Word) : (Lanes.apply (a, 0#64) (b, 0#64) Lanes.lowQ).1 = a := rfl
  have high (a b : Word) : (Lanes.apply (a, 0#64) (b, 0#64) Lanes.lowQ).2 = b := rfl
  simp only [low, high, show r 4 + 18446744073709550624#64 = r 4 - 992#64 by bv_decide,
    show r 4 + 18446744073709550656#64 = r 4 - 960#64 by bv_decide,
    show r 4 + 18446744073709550632#64 = r 4 - 984#64 by bv_decide,
    show r 4 + 18446744073709550616#64 = r 4 - 1000#64 by bv_decide,
    show r 4 + 18446744073709550680#64 = r 4 - 936#64 by bv_decide,
    show r 4 + 18446744073709550640#64 = r 4 - 976#64 by bv_decide,
    show r 4 + 18446744073709550648#64 = r 4 - 968#64 by bv_decide,
    show r 4 + 18446744073709550664#64 = r 4 - 952#64 by bv_decide,
    show r 4 + 18446744073709550672#64 = r 4 - 944#64 by bv_decide,
    show r 4 + 18446744073709550688#64 = r 4 - 928#64 by bv_decide,
    show r 4 + 18446744073709550696#64 = r 4 - 920#64 by bv_decide,
    show r 4 + 18446744073709550360#64 = r 4 - 1256#64 by bv_decide,
    show r 4 + 18446744073709550392#64 = r 4 - 1224#64 by bv_decide,
    show r 4 + 18446744073709550712#64 = r 4 - 904#64 by bv_decide]
  refine leads_pause (known := fun fin =>
    Changes [(r 4 - 1000#64, 16), (r 4 - 984#64, 72)] heap fin ∧
    LogValues (r 4 - 984#64) (r 4 - 1256#64) (r 4 - 1224#64) fin)
    ⟨?_, ?_⟩ fun fin ⟨step, values⟩ => ?_
  · exact changes_store (changes_store (changes_store (changes_store (changes_store
      (changes_store (changes_store (changes_store (changes_store (changes_store
      (changes_store (fun _ _ => rfl)
      (show Part (r 4 - 992#64, 4) (r 4 - 1000#64, 16) by region) (.head _) _)
      (show Part (r 4 - 960#64, 8) (r 4 - 984#64, 72) by region) (.tail _ (.head _)) _)
      (show Part (r 4 - 984#64, 8) (r 4 - 984#64, 72) by region) (.tail _ (.head _)) _)
      (show Part (r 4 - 1000#64, 8) (r 4 - 1000#64, 16) by region) (.head _) _)
      (show Part (r 4 - 936#64, 8) (r 4 - 984#64, 72) by region) (.tail _ (.head _)) _)
      (show Part (r 4 - 976#64, 8) (r 4 - 984#64, 72) by region) (.tail _ (.head _)) _)
      (show Part (r 4 - 968#64, 8) (r 4 - 984#64, 72) by region) (.tail _ (.head _)) _)
      (show Part (r 4 - 952#64, 8) (r 4 - 984#64, 72) by region) (.tail _ (.head _)) _)
      (show Part (r 4 - 944#64, 8) (r 4 - 984#64, 72) by region) (.tail _ (.head _)) _)
      (show Part (r 4 - 928#64, 8) (r 4 - 984#64, 72) by region) (.tail _ (.head _)) _)
      (show Part (r 4 - 920#64, 8) (r 4 - 984#64, 72) by region) (.tail _ (.head _)) _
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      try simp only [show r 4 - 984#64 + 8#64 = r 4 - 976#64 by bv_decide,
        show r 4 - 984#64 + 16#64 = r 4 - 968#64 by bv_decide,
        show r 4 - 984#64 + 24#64 = r 4 - 960#64 by bv_decide,
        show r 4 - 984#64 + 32#64 = r 4 - 952#64 by bv_decide,
        show r 4 - 984#64 + 40#64 = r 4 - 944#64 by bv_decide,
        show r 4 - 984#64 + 48#64 = r 4 - 936#64 by bv_decide,
        show r 4 - 984#64 + 56#64 = r 4 - 928#64 by bv_decide,
        show r 4 - 984#64 + 64#64 = r 4 - 920#64 by bv_decide]
      x_fact
  have ownHead : H.Owned heap (r 4 - 1000#64) 16 := built.owned (b := applyHead r) (by simp)
  have ownList : H.Owned heap (r 4 - 984#64) 72 := built.owned (b := applyList r) (by simp)
  have since : Since H [] [(r 4 - 1000#64, 16), (r 4 - 984#64, 72)] 0 heap fin := by
    refine .changes step ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨ownHead, ownList⟩
  have gap (q : Word × Nat) (one : Apart (r 4 - 1000#64, 16) q)
      (two : Apart (r 4 - 984#64, 72) q) :
      ∀ s ∈ [(r 4 - 1000#64, 16), (r 4 - 984#64, 72)], Apart s q := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨one, two⟩
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs fin :=
    name.since since (built.owned (b := applyName r) (by simp))
      (gap _ (by region) (by region))
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs fin :=
    text.since since (built.owned (b := applyReason r) (by simp))
      (gap _ (by region) (by region))
  replace empty : StringAt (user p) H (r 4 - 1192#64) 0 [] fin :=
    empty.since since (built.owned (b := applyText r) (by simp))
      (gap _ (by region) (by region))
  replace stream : StreamAt (user p) H lang (r 4 - 904#64) sbs fin :=
    stream_since stream since (built.owned (b := applyStream r) (by simp))
      (gap _ (by region) (by region))
  have carry (a : Nat) (fit : a ≤ 56) :
      readLE fin (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 =
        readLE heap (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 :=
    read_copied fun i lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (changes_copy step (gap (applyLow r) (by region) (by region))) (a + i) (by
        omega)
  replace spilled : readLE fin (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide] at spilled ⊢
    exact (carry 56 (by omega)).trans spilled
  replace sso : readLE fin (r 4 - 1440#64) 8 = r 4 - 1176#64 := by
    rw [show r 4 - 1440#64 = r 4 - 1480#64 + BitVec.ofNat 64 40 by bv_decide] at sso ⊢
    exact (carry 40 (by omega)).trans sso
  replace held : readLE fin (r 4 - 1432#64) 8 = r 4 - 904#64 := by
    rw [show r 4 - 1432#64 = r 4 - 1480#64 + BitVec.ofNat 64 48 by bv_decide] at held ⊢
    exact (carry 48 (by omega)).trans held
  have noted := built.stored step (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨(show Owned (reads p) (writes p) 8 (r 4 - 1000#64, 16) by region).write,
      applyHead r, by simp, .refl⟩,
      (show Owned (reads p) (writes p) 8 (r 4 - 984#64, 72) by region).write, applyList r,
      by simp, .refl⟩)
  clear carry since ownHead ownList step
  have ⟨_, later⟩ := noted.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  x_run code'
  refine leads_applyPush entry noted (by simp) rfl fun out2 pushedState pushed2 back2 used2 => ?_
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs out2 :=
    name.settled (used2.copies (applyName r) (by simp))
      fun d j pos nonzero mem => used2.blocks d j pos nonzero (by simp [mem])
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs out2 :=
    text.settled (used2.copies (applyReason r) (by simp))
      fun d j pos nonzero mem => used2.blocks d j pos nonzero (by simp [mem])
  replace empty : StringAt (user p) H (r 4 - 1192#64) 0 [] out2 :=
    empty.settled (used2.copies (applyText r) (by simp))
      fun _ _ _ _ mem => absurd mem (List.not_mem_nil)
  replace stream : StreamAt (user p) H lang (r 4 - 904#64) sbs out2 :=
    stream_settled stream (used2.copies (applyStream r) (by simp))
      fun d j pos nonzero mem => used2.blocks d j pos nonzero (by simp [mem])
  replace values : LogValues (r 4 - 984#64) (r 4 - 1256#64) (r 4 - 1224#64) out2 := by
    have copy : Copy fin out2 (r 4 - 984#64) (r 4 - 984#64) 72 :=
      used2.copies (applyList r) (by simp)
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8⟩ := values
    exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
      by x_fact, by x_fact⟩
  have carry (a : Nat) (fit : a ≤ 56) :
      readLE out2 (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 =
        readLE fin (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 :=
    read_copied fun i lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact pushed2 (a + i) (by omega)
  replace spilled : readLE out2 (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide] at spilled ⊢
    exact (carry 56 (by omega)).trans spilled
  replace sso : readLE out2 (r 4 - 1440#64) 8 = r 4 - 1176#64 := by
    rw [show r 4 - 1440#64 = r 4 - 1480#64 + BitVec.ofNat 64 40 by bv_decide] at sso ⊢
    exact (carry 40 (by omega)).trans sso
  replace held : readLE out2 (r 4 - 1432#64) 8 = r 4 - 904#64 := by
    rw [show r 4 - 1432#64 = r 4 - 1480#64 + BitVec.ofNat 64 48 by bv_decide] at held ⊢
    exact (carry 48 (by omega)).trans held
  clear carry pushed2
  refine leads_applyCall
    (X := applyList r ::
      (applyStream r :: sbs ++ (applyName r :: nbs ++ applyReason r :: rbs)))
    (rest := [applyHash r, applyLow r, (r 4 - 1416#64, 128), applyText r, applyCopy r,
      (r 4 - 1128#64, 128), applyHead r, (r 4 - 912#64, 8), (r 4 - 528#64, 8),
      (r 4 - 1048568#64, 2608)])
    entry (ret := coreAMD64ConnectTipBase + 927#64) pushedState (by fail_perm) (by simp)
      (by x_fact) (by x_fact) back2 (by unfold Canonical; decide) (by omega)
      (fun _ _ _ ready => entry.logs.prints ready (by region) (by region) (by region)
        (by region) values stream name text (by x_fact) (by x_fact) (by x_fact) (by x_fact))
      (fun _ _ _ _ h => by
        obtain ⟨_, bs, form, _, _, _, apart⟩ := h
        exact apart)
      fun fb q3 g3 E3 out3 q34 saves3 forward3 copy3 result3 printed still3 => ?_
  obtain ⟨phase, sbs', rfl, stream, name, text, _⟩ := result3
  subst phase
  replace empty : StringAt (user p) H (r 4 - 1192#64) 0 [] out3 :=
    empty.settled (still3.copies (applyText r) (by simp))
      fun _ _ _ _ mem => absurd mem (List.not_mem_nil)
  have carry (a : Nat) (fit : a ≤ 56) :
      readLE out3 (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 =
        readLE out2 (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 :=
    read_copied fun i lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact copy3 (a + i) (by omega)
  replace spilled : readLE out3 (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide] at spilled ⊢
    exact (carry 56 (by omega)).trans spilled
  replace sso : readLE out3 (r 4 - 1440#64) 8 = r 4 - 1176#64 := by
    rw [show r 4 - 1440#64 = r 4 - 1480#64 + BitVec.ofNat 64 40 by bv_decide] at sso ⊢
    exact (carry 40 (by omega)).trans sso
  replace held : readLE out3 (r 4 - 1432#64) 8 = r 4 - 904#64 := by
    rw [show r 4 - 1432#64 = r 4 - 1480#64 + BitVec.ofNat 64 48 by bv_decide] at held ⊢
    exact (carry 48 (by omega)).trans held
  clear carry copy3
  have ownLow : H.Owned out3 (r 4 - 1480#64) 64 := printed.owned (b := applyLow r) (by simp)
  have ⟨_, later⟩ := printed.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  x_run code'
  have stored := printed.store (a := r 4 + 18446744073709550168#64)
    (v := r 4 + 18446744073709550456#64) (by simp) (by region) (by region)
  obtain ⟨saved, at_s⟩ : ∃ x, x = storeLE 8 out3 (r 4 + 18446744073709550168#64)
      (r 4 + 18446744073709550456#64) := ⟨_, rfl⟩
  rw [← at_s] at stored ⊢
  simp only [show r 4 + 18446744073709550168#64 = r 4 - 1448#64 by bv_decide,
    show r 4 + 18446744073709550456#64 = r 4 - 1160#64 by bv_decide] at at_s
  have change : Changes [(r 4 - 1448#64, 8)] out3 saved := by
    rw [at_s]
    exact changes_store (fun _ _ => rfl) .refl (.head _) _
  have copied : readLE saved (r 4 - 1448#64) 8 = r 4 - 1160#64 := by
    rw [at_s]
    x_fact
  clear at_s
  have since : Since H [] [(r 4 - 1448#64, 8)] 0 out3 saved :=
    .changes change (List.forall_mem_singleton.mpr (used_part ownLow
      (show Part (r 4 - 1448#64, 8) (r 4 - 1480#64, 64) by region)))
  have gap (q : Word × Nat) (one : Apart (r 4 - 1448#64, 8) q) :
      ∀ s ∈ [(r 4 - 1448#64, 8)], Apart s q := List.forall_mem_singleton.mpr one
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs saved :=
    name.since since (printed.owned (b := applyName r) (by simp)) (gap _ (by region))
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs saved :=
    text.since since (printed.owned (b := applyReason r) (by simp)) (gap _ (by region))
  replace empty : StringAt (user p) H (r 4 - 1192#64) 0 [] saved :=
    empty.since since (printed.owned (b := applyText r) (by simp)) (gap _ (by region))
  replace stream : StreamAt (user p) H lang (r 4 - 904#64) sbs' saved :=
    stream_since stream since (printed.owned (b := applyStream r) (by simp)) (gap _ (by region))
  replace spilled : readLE saved (r 4 - 1424#64) 8 = r 4 - 1224#64 :=
    (read_copied (changes_copy change (gap (r 4 - 1424#64, 8) (by region)))).trans spilled
  replace sso : readLE saved (r 4 - 1440#64) 8 = r 4 - 1176#64 :=
    (read_copied (changes_copy change (gap (r 4 - 1440#64, 8) (by region)))).trans sso
  clear since change ownLow gap
  refine leads_applyPush entry stored (by simp) rfl
    fun out4 ready4 pushed4 back4 used4 => ?_
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs out4 :=
    name.settled (used4.copies (applyName r) (by simp))
      fun d j pos nonzero mem => used4.blocks d j pos nonzero (by simp [mem])
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs out4 :=
    text.settled (used4.copies (applyReason r) (by simp))
      fun d j pos nonzero mem => used4.blocks d j pos nonzero (by simp [mem])
  replace empty : StringAt (user p) H (r 4 - 1192#64) 0 [] out4 :=
    empty.settled (used4.copies (applyText r) (by simp))
      fun _ _ _ _ mem => absurd mem (List.not_mem_nil)
  replace stream : StreamAt (user p) H lang (r 4 - 904#64) sbs' out4 :=
    stream_settled stream (used4.copies (applyStream r) (by simp))
      fun d j pos nonzero mem => used4.blocks d j pos nonzero (by simp [mem])
  have carry (a : Nat) (fit : a ≤ 56) :
      readLE out4 (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 =
        readLE saved (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 :=
    read_copied fun i lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact pushed4 (a + i) (by omega)
  replace spilled : readLE out4 (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide] at spilled ⊢
    exact (carry 56 (by omega)).trans spilled
  replace sso : readLE out4 (r 4 - 1440#64) 8 = r 4 - 1176#64 := by
    rw [show r 4 - 1440#64 = r 4 - 1480#64 + BitVec.ofNat 64 40 by bv_decide] at sso ⊢
    exact (carry 40 (by omega)).trans sso
  replace copied : readLE out4 (r 4 - 1448#64) 8 = r 4 - 1160#64 := by
    rw [show r 4 - 1448#64 = r 4 - 1480#64 + BitVec.ofNat 64 32 by bv_decide] at copied ⊢
    exact (carry 32 (by omega)).trans copied
  clear carry pushed4
  refine leads_applyCall
    (X := applyCopy r :: applyStream r :: sbs')
    (rest := (applyName r :: nbs) ++ (applyReason r :: rbs) ++
      [applyHash r, applyLow r, (r 4 - 1416#64, 128), applyText r, (r 4 - 1128#64, 128),
        applyHead r, applyList r, (r 4 - 912#64, 8), (r 4 - 528#64, 8),
        (r 4 - 1048568#64, 2608)])
    entry (ret := coreAMD64ConnectTipBase + 956#64) ready4 (by fail_perm) (by simp)
      (by x_fact) (by x_fact) back4 (by unfold Canonical; decide) (by omega)
      (fun _ _ _ ready => entry.logs.copies ready (by region) (by region) stream (by x_fact)
        (by x_fact))
      (fun _ _ _ _ h => by
        obtain ⟨_, _, cs, form, _, _, apart⟩ := h
        exact apart)
      fun fc q5 g5 E5 out5 q54 saves5 forward5 copy5 result5 wrote still5 => ?_
  obtain ⟨phase, cn, cs, rfl, string, stream, _⟩ := result5
  subst phase
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs out5 :=
    name.settled (still5.copies (applyName r) (by simp))
      fun d j pos nonzero mem => still5.blocks d j pos nonzero (by simp [mem])
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs out5 :=
    text.settled (still5.copies (applyReason r) (by simp))
      fun d j pos nonzero mem => still5.blocks d j pos nonzero (by simp [mem])
  replace empty : StringAt (user p) H (r 4 - 1192#64) 0 [] out5 :=
    empty.settled (still5.copies (applyText r) (by simp))
      fun _ _ _ _ mem => absurd mem (List.not_mem_nil)
  have carry (a : Nat) (fit : a ≤ 56) :
      readLE out5 (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 =
        readLE out4 (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 :=
    read_copied fun i lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact copy5 (a + i) (by omega)
  replace sso : readLE out5 (r 4 - 1440#64) 8 = r 4 - 1176#64 := by
    rw [show r 4 - 1440#64 = r 4 - 1480#64 + BitVec.ofNat 64 40 by bv_decide] at sso ⊢
    exact (carry 40 (by omega)).trans sso
  replace spilled : readLE out5 (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide] at spilled ⊢
    exact (carry 56 (by omega)).trans spilled
  replace copied : readLE out5 (r 4 - 1448#64) 8 = r 4 - 1160#64 := by
    rw [show r 4 - 1448#64 = r 4 - 1480#64 + BitVec.ofNat 64 32 by bv_decide] at copied ⊢
    exact (carry 32 (by omega)).trans copied
  clear carry copy5
  refine next q5 g5 out5 cn cs sbs' ⟨q54, by x_fact, by x_fact, by x_fact, forward5⟩
    (by x_fact) (by x_fact) (by x_fact) copied sso spilled string stream empty name
    text ?_
  rw [show n + 3 * c = n + c + c + c by omega]
  exact wrote.perm (by fail_perm)

end BtcLean.Impl.ISA.X86.Chain
