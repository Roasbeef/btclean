import BtcLean.Impl.ISA.RV64.Parse.CopyWord
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyLend
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyPrint
import BtcLean.Impl.ISA.X86.Chain.Tip.FailParts

/-!
  # The log message about a rejected block in Core's `ConnectTip` on x86-64

  Checked claims:
  * `leads_applyWrite`: the program writes the message to the log and returns the block of its
    string.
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
  {c k z n ln lr cn : Nat} {m0 m mid : Memory} {r u : Nat → Word} {g : Flags} {i : Stage}
  {V W : ChainView} {R ts us es nbs rbs : List (Word × Nat)} {f : TipPhase}
  {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program returns the block of the message, if there is one, and removes the arguments from
the stack. -/
private theorem leads_applyDropMessage {rest : List (Word × Nat)}
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W (es ++ rest) n mid)
    (low : applyLow r ∈ rest) (u4 : u 4 = r 4 - 1512#64) (u5 : u 5 = r 4 - 8#64)
    (df : Forward u) (sso : readLE mid (r 4 - 1440#64) 8 = r 4 - 1176#64)
    (string : StringAt (user p) H (r 4 - 1192#64) ln es mid)
    (next : ∀ q g' heap, q 4 = r 4 - 1480#64 → Keeps [3, 5, 12, 13, 14, 15] q u → Forward q →
      ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W rest n heap →
        RangesKept H rest mid heap →
          Leads p lib ⟨coreAMD64ConnectTipBase + 1281#64, q, g', heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 1242#64, u, g, mid, fs⟩ post := by
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  obtain ⟨size, a, ptr, ⟨none, short, at_⟩ | ⟨cap, one, fit, small, room, nonzero, mine, live,
    off⟩⟩ := string
  · subst none
    have inside : a = r 4 - 1176#64 := by
      rw [at_]
      bv_decide
    x_run code'
    rw [ite_eq_left (show a = r 4 + 18446744073709550440#64 by rw [inside]; bv_decide)]
    exact next _ _ mid (by x_fact) (by x_keeps) (by x_fact) (by simpa using state) (.refl ..)
  · subst one
    have other : a ≠ r 4 + 18446744073709550440#64 := by
      rw [show r 4 + 18446744073709550440#64 = r 4 - 1176#64 by bv_decide]
      exact fun same => heap_outside off (same.trans (by bv_decide))
    x_run code'
    rw [ite_eq_right other]
    have capacity : readLE mid (r 4 - 1176#64) 8 = BitVec.ofNat 64 cap := by
      rw [← room]
      congr 1
      bv_decide
    unfold largeLimit at small
    have deep : H.Owned mid (applyDeep r).1 (applyDeep r).2 := by
      have ⟨⟨_, _, _, run⟩, _⟩ := id state
      exact run.run.node.owned _ (.head _)
    replace state : ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W
        ((a, cap + 1) :: rest) n mid := state
    x_run code'
    obtain ⟨called, at_c⟩ : ∃ x, x = storeLE 8 mid (r 4 + 18446744073709550128#64)
        (coreAMD64ConnectTipBase + 1281#64) := ⟨_, rfl⟩
    have push : Changes [(r 4 - 1488#64, 8)] mid called := by
      rw [at_c, apply_pushed]
      exact changes_store (fun _ _ => rfl) .refl (.head _) _
    have below : Part (r 4 - 1488#64, 8) (applyDeep r) := by region
    have here : H.block called a (cap + 1) :=
      (Heap.same push (List.forall_mem_singleton.mpr (used_part deep below))).2.1 ▸ live
    have pushed : readLE called (r 4 - 1488#64) 8 = coreAMD64ConnectTipBase + 1281#64 := by
      rw [at_c, apply_pushed]
      x_fact
    rw [show storeLE 8 mid (r 4 + 18446744073709550128#64) 4304577#64 = called from at_c.symm]
    have pushKept : RangesKept H rest mid called := by
      have ⟨⟨_, _, _, run⟩, _⟩ := id state
      have mine (b : Word × Nat) (mem : b ∈ rest) :=
        run.mine (b := b) (List.mem_append_left _ (.tail _ mem))
      exact Since.settled (gone := []) (.changes push (List.forall_mem_singleton.mpr
        (used_part (run.run.node.owned _ (.head _)) below))) (by simp)
          (fun b mem => (mine b mem).1) fun b mem t other => by
            obtain rfl := List.mem_singleton.mp other
            exact ((mine b mem).2 _ (.head _)).mono below
    replace state : ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W
        ((a, cap + 1) :: rest) n called := by
      have ⟨_, _, _, run⟩ := state.1
      exact state.aside (j := 0) (.changes push (List.forall_mem_singleton.mpr
          (used_part (run.run.node.owned _ (.head _)) below)))
        (changes_frozen (p := user p) push (List.forall_mem_singleton.mpr
          (show RV64.Span (writes p) (r 4 - 1488#64) 8 by region)))
        (List.forall_mem_singleton.mpr (.inl below))
    clear at_c
    have ⟨kept', _⟩ := state.base entry.ready.later
    have ⟨_, _, keep, _, _⟩ := kept'.1
    have below' : Owned (reads p) (writes p) 16 (r 4 - 1488#64 - 4104#64, 4104) := by region
    have shown : Shown (reads p) 8 (r 4 - 1488#64, 8) := by region
    x_heap (leads_delete (H := H) (n := cap + 1) (small := by omega) entry.cover.heaps
      (link := by
        simp only [↓readPut]
        rw [apply_pushed, pushed, Wide.Canonical]
        decide)
      (size := by
        simp only [↓readPut]
        rw [BitVec.ofNat_add])
      (block := here)) with q done same keeps release
    obtain ⟨state, still⟩ := state.release release (by omega) same
      (List.forall_mem_singleton.mpr (by
        show Part (r 4 + 18446744073709546032#64, 4096) (applyDeep r)
        rw [show r 4 + 18446744073709546032#64 = r 4 - 5584#64 by bv_decide]
        region))
    exact next q _ done (by x_fact) (by x_keeps) (by x_fact) state (pushKept.trans still)

/-- The parts of the frame while the program writes the message, without its string. -/
private abbrev writeRest (r : Nat → Word) (nbs rbs : List (Word × Nat)) : List (Word × Nat) :=
  (applyName r :: nbs) ++ (applyReason r :: rbs) ++
    [applyHash r, applyLow r, (r 4 - 1416#64, 128), applyCopy r, (r 4 - 1128#64, 128),
      applyHead r, applyList r, (r 4 - 912#64, 8), applyStream r, (r 4 - 528#64, 8),
      (r 4 - 1048568#64, 2608)]

set_option maxRecDepth 65536 in
/-- The program writes the message to the log and returns the block of its string. -/
theorem leads_applyWrite
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W
      (es ++ failOwn r nbs rbs) n mid)
    (regs : FailRegs r t u) (u12 : u 12 = 14#64) (u13 : u 13 = 12675033#64)
    (u14 : u 14 = r 4 - 1256#64)
    (sso : readLE mid (r 4 - 1440#64) 8 = r 4 - 1176#64)
    (spilled : readLE mid (r 4 - 1424#64) 8 = r 4 - 1224#64)
    (message : StringAt (user p) H (r 4 - 1192#64) cn es mid)
    (name : StringAt (user p) H (r 4 - 1256#64) ln nbs mid)
    (text : StringAt (user p) H (r 4 - 1224#64) lr rbs mid)
    (enough : n + 2 * c ≤ applyRoom c z)
    (next : ∀ q g' heap, FailRegs r t q → q 14 = r 4 - 1256#64 →
      readLE heap (r 4 - 1424#64) 8 = r 4 - 1224#64 →
        StringAt (user p) H (r 4 - 1256#64) ln nbs heap →
          StringAt (user p) H (r 4 - 1224#64) lr rbs heap →
            ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W (failOwn r nbs rbs)
              (n + 2 * c) heap →
                Leads p lib ⟨coreAMD64ConnectTipBase + 1281#64, q, g', heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 1189#64, u, g, mid, fs⟩ post := by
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
  replace message : StringAt (user p) H (r 4 - 1192#64) cn es out :=
    message.settled (used.copies (applyText r) (by simp [failOwn, failRest]))
      fun d j pos nonzero mem => used.blocks d j pos nonzero (List.mem_append_left _ mem)
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs out :=
    name.settled (used.copies (applyName r) (by simp [failOwn]))
      fun d j pos nonzero mem => used.blocks d j pos nonzero (by simp [failOwn, mem])
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs out :=
    text.settled (used.copies (applyReason r) (by simp [failOwn]))
      fun d j pos nonzero mem => used.blocks d j pos nonzero (by simp [failOwn, mem])
  have carry (a : Nat) (fit : a ≤ 56) :
      readLE out (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 =
        readLE mid (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 :=
    read_copied fun i lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact pushed (a + i) (by omega)
  replace sso : readLE out (r 4 - 1440#64) 8 = r 4 - 1176#64 := by
    rw [show r 4 - 1440#64 = r 4 - 1480#64 + BitVec.ofNat 64 40 by bv_decide] at sso ⊢
    exact (carry 40 (by omega)).trans sso
  replace spilled : readLE out (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide] at spilled ⊢
    exact (carry 56 (by omega)).trans spilled
  clear carry pushed used
  refine leads_applyBare entry (ret := coreAMD64ConnectTipBase + 1194#64) ready
    (by simp [failOwn, failRest]) (by x_fact) (by x_fact) back (by unfold Canonical; decide)
    (by omega) (fun _ _ _ tip => entry.calls.log tip)
    fun q2 g2 out2 q24 saves2 forward2 copy2 found logged still2 => ?_
  replace message : StringAt (user p) H (r 4 - 1192#64) cn es out2 :=
    message.settled (still2.copies (applyText r) (by simp [failOwn, failRest]))
      fun d j pos nonzero mem => still2.blocks d j pos nonzero (List.mem_append_left _ mem)
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs out2 :=
    name.settled (still2.copies (applyName r) (by simp [failOwn]))
      fun d j pos nonzero mem => still2.blocks d j pos nonzero (by simp [failOwn, mem])
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs out2 :=
    text.settled (still2.copies (applyReason r) (by simp [failOwn]))
      fun d j pos nonzero mem => still2.blocks d j pos nonzero (by simp [failOwn, mem])
  have carry (a : Nat) (fit : a ≤ 56) :
      readLE out2 (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 =
        readLE out (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 :=
    read_copied fun i lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact copy2 (a + i) (by omega)
  replace sso : readLE out2 (r 4 - 1440#64) 8 = r 4 - 1176#64 := by
    rw [show r 4 - 1440#64 = r 4 - 1480#64 + BitVec.ofNat 64 40 by bv_decide] at sso ⊢
    exact (carry 40 (by omega)).trans sso
  replace spilled : readLE out2 (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide] at spilled ⊢
    exact (carry 56 (by omega)).trans spilled
  clear carry copy2 still2
  have ⟨_, later2⟩ := logged.base entry.ready.later
  have code' := (entry.act.frozen later2) .connectTip
  have q25 : q2 5 = r 4 - 8#64 := by x_fact
  x_run code'
  simp only [show r 4 + 18446744073709550128#64 = r 4 - 1488#64 by bv_decide,
    show r 4 + 18446744073709550120#64 = r 4 - 1496#64 by bv_decide,
    show r 4 + 18446744073709550112#64 = r 4 - 1504#64 by bv_decide,
    show r 4 + 18446744073709550104#64 = r 4 - 1512#64 by bv_decide,
    show r 4 + 18446744073709550096#64 = r 4 - 1520#64 by bv_decide]
  obtain ⟨fin, at_f⟩ : ∃ x, x = storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 out2
      (r 4 - 1488#64) 4#64) (r 4 - 1496#64) 18446744073709551615#64) (r 4 - 1504#64)
      12675033#64) (r 4 - 1512#64) 14#64) (r 4 - 1520#64) 4304538#64 := ⟨_, rfl⟩
  rw [← at_f]
  have step : Changes [(r 4 - 1520#64, 40)] out2 fin := by
    rw [at_f]
    exact changes_store (changes_store (changes_store (changes_store (changes_store
      (fun _ _ => rfl)
      (show Part (r 4 - 1488#64, 8) (r 4 - 1520#64, 40) by region) (.head _) _)
      (show Part (r 4 - 1496#64, 8) (r 4 - 1520#64, 40) by region) (.head _) _)
      (show Part (r 4 - 1504#64, 8) (r 4 - 1520#64, 40) by region) (.head _) _)
      (show Part (r 4 - 1512#64, 8) (r 4 - 1520#64, 40) by region) (.head _) _)
      (show Part (r 4 - 1520#64, 8) (r 4 - 1520#64, 40) by region) (.head _) _
  have level : readLE fin (r 4 - 1488#64) 8 = 4#64 := by
    rw [at_f]
    x_fact
  have category : readLE fin (r 4 - 1496#64) 8 = 18446744073709551615#64 := by
    rw [at_f]
    x_fact
  have file : readLE fin (r 4 - 1504#64) 8 = 12675033#64 := by
    rw [at_f]
    x_fact
  have size : readLE fin (r 4 - 1512#64) 8 = 14#64 := by
    rw [at_f]
    x_fact
  have link : readLE fin (r 4 - 1520#64) 8 = coreAMD64ConnectTipBase + 1242#64 := by
    rw [at_f]
    exact Eq.trans (b := 4304538#64) (by x_fact) rfl
  clear at_f
  have below : Part (r 4 - 1520#64, 40) (applyDeep r) := by region
  have deep : H.Owned out2 (applyDeep r).1 (applyDeep r).2 := by
    have ⟨⟨_, _, _, run⟩, _⟩ := id logged
    exact run.run.node.owned _ (.head _)
  have since : Since H [] [(r 4 - 1520#64, 40)] 0 out2 fin :=
    .changes step (List.forall_mem_singleton.mpr (used_part deep below))
  have gap (q : Word × Nat) (one : Apart (r 4 - 1520#64, 40) q) :
      ∀ s ∈ [(r 4 - 1520#64, 40)], Apart s q := List.forall_mem_singleton.mpr one
  have own (a : Word) (mem : (a, 32) ∈ es ++ failOwn r nbs rbs) : H.Owned out2 a 32 :=
    logged.owned (b := (a, 32)) mem
  replace message : StringAt (user p) H (r 4 - 1192#64) cn es fin :=
    message.since since (own _ (by simp [failOwn, failRest])) (gap _ (by region))
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs fin :=
    name.since since (own _ (by simp [failOwn])) (gap _ (by region))
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs fin :=
    text.since since (own _ (by simp [failOwn])) (gap _ (by region))
  have same (a : Word) (apart : Apart (r 4 - 1520#64, 40) (a, 8)) :
      readLE fin a 8 = readLE out2 a 8 := read_copied (changes_copy step (gap _ apart))
  replace sso := (same _ (show Apart (r 4 - 1520#64, 40) (r 4 - 1440#64, 8) by region)).trans sso
  replace spilled := (same _ (show Apart (r 4 - 1520#64, 40) (r 4 - 1424#64, 8) by
    region)).trans spilled
  have data := same _ (show Apart (r 4 - 1520#64, 40) (r 4 - 1192#64, 8) by region)
  have length := same _ (show Apart (r 4 - 1520#64, 40) (r 4 - 1184#64, 8) by region)
  replace logged : ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W
      (es ++ failOwn r nbs rbs) (n + c) fin :=
    logged.aside (j := 0) (.changes step (List.forall_mem_singleton.mpr (used_part deep below)))
      (changes_frozen (p := user p) step (List.forall_mem_singleton.mpr
        (show RV64.Span (writes p) (r 4 - 1520#64) 40 by region)))
      (List.forall_mem_singleton.mpr (.inl below))
  replace logged := logged.perm (as := (applyText r :: es) ++ writeRest r nbs rbs) (by
    dsimp only [writeRest]
    fail_perm)
  clear same gap since step own deep
  have whole : Owned (reads p) (writes p) 16 (applyDeep r) := by
    have below := apply_below entry
    region
  have shown : Shown (reads p) 8 (r 4 - 1512#64, 32) := by region
  refine leads_applyPrint (X := applyText r :: es) (rest := writeRest r nbs rbs)
    (ret := coreAMD64ConnectTipBase + 1242#64) (good := StringAt (user p) H (r 4 - 1192#64) cn es)
    entry logged (by simp [writeRest]) (by x_fact) (by x_fact) link
    (by unfold Canonical; decide) (by omega)
    (fun _ _ _ ready => entry.logs.writes (a := r 4 - 1192#64) ready (by region) message
      (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
      (by
        simp only [↓readPut]
        rw [show r 4 - 1520#64 + 8#64 = r 4 - 1512#64 by bv_decide]
        exact shown)
      (by x_fact) (by x_fact) (by x_fact) (by x_fact))
    fun q3 g3 out3 q34 saves3 forward3 printed message3 still3 => ?_
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs out3 :=
    name.settled (still3.copies (applyName r) (by simp [writeRest]))
      fun d j pos nonzero mem => still3.blocks d j pos nonzero (by simp [writeRest, mem])
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs out3 :=
    text.settled (still3.copies (applyReason r) (by simp [writeRest]))
      fun d j pos nonzero mem => still3.blocks d j pos nonzero (by simp [writeRest, mem])
  have carry (a : Nat) (fit : a ≤ 56) :
      readLE out3 (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 =
        readLE fin (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 :=
    read_copied fun i lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact still3.copies (applyLow r) (by simp [writeRest]) (a + i)
        (show a + i < 64 by omega)
  replace sso : readLE out3 (r 4 - 1440#64) 8 = r 4 - 1176#64 := by
    rw [show r 4 - 1440#64 = r 4 - 1480#64 + BitVec.ofNat 64 40 by bv_decide] at sso ⊢
    exact (carry 40 (by omega)).trans sso
  replace spilled : readLE out3 (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide] at spilled ⊢
    exact (carry 56 (by omega)).trans spilled
  replace printed := printed.perm (as := es ++ failOwn r nbs rbs) (by
    dsimp only [writeRest]
    fail_perm)
  refine leads_applyDropMessage (rest := failOwn r nbs rbs) entry printed
    (by simp [failOwn, failRest]) q34 (by x_fact) forward3 sso message3
    fun q4' g4 out4 q44 saves4 forward4 last still4 => ?_
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs out4 :=
    name.settled (still4.copies (applyName r) (by simp [failOwn]))
      fun d j pos nonzero mem => still4.blocks d j pos nonzero (by simp [failOwn, mem])
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs out4 :=
    text.settled (still4.copies (applyReason r) (by simp [failOwn]))
      fun d j pos nonzero mem => still4.blocks d j pos nonzero (by simp [failOwn, mem])
  replace spilled : readLE out4 (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide] at spilled ⊢
    refine (read_copied (fun i lt => ?_)).trans spilled
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact still4.copies (applyLow r) (by simp [failOwn, failRest]) (56 + i)
      (show 56 + i < 64 by omega)
  refine next _ _ out4 ⟨q44, by x_fact, by x_fact, by x_fact, forward4⟩ (by x_fact) spilled
    name text ?_
  rw [show n + 2 * c = n + c + c by omega]
  exact last

end BtcLean.Impl.ISA.X86.Chain
