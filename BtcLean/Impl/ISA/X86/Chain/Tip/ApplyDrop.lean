import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyCheck
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyLend
import BtcLean.Impl.ISA.X86.Chain.Tip.FailParts

/-!
  # The end of the stream in Core's `ConnectTip` on x86-64

  Checked claims:
  * `leads_applyDrop`: the program destroys the stream and moves the message into the string that
    it writes to the log.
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
  {V W : ChainView} {R ts us cs sbs nbs rbs rest : List (Word × Nat)} {f : TipPhase}
  {post : State → Prop}

/-- The parts of the frame after the text of the stream, without the stream. -/
private abbrev dropRest (r : Nat → Word) (cs nbs rbs : List (Word × Nat)) : List (Word × Nat) :=
  (applyCopy r :: cs) ++ [applyHead r, applyList r] ++ (applyName r :: nbs) ++
    (applyReason r :: rbs) ++ [applyHash r, applyLow r, (r 4 - 1416#64, 128), applyText r,
      (r 4 - 1128#64, 128), (r 4 - 912#64, 8), (r 4 - 528#64, 8), (r 4 - 1048568#64, 2608)]

set_option maxRecDepth 65536 in
/-- The program writes the tables for the end of the stream and returns the block of the text in
the stream, if there is one. -/
private theorem leads_applyDropText
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W
      (formOwn r cs sbs nbs rbs) n mid)
    (u4 : u 4 = r 4 - 1480#64) (u5 : u 5 = r 4 - 8#64) (df : Forward u)
    (text : StringAt (user p) H (r 4 - 824#64) ln sbs mid)
    (next : ∀ q g' heap, q 4 = r 4 - 1480#64 → Keeps [3, 5, 12, 13, 14, 15] q u → Forward q →
      ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W
        (applyStream r :: dropRest r cs nbs rbs) n heap →
      RangesKept H (dropRest r cs nbs rbs) mid heap →
      Copy mid heap (r 4 - 840#64) (r 4 - 840#64) 16 →
      Copy mid heap (r 4 - 752#64) (r 4 - 752#64) 224 →
        Leads p lib ⟨coreAMD64ConnectTipBase + 1040#64, q, g', heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 956#64, u, g, mid, fs⟩ post := by
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  obtain ⟨size, a, ptr, place⟩ := text
  x_run code' 1019
  have low (a b : Word) : (Lanes.apply (a, 0#64) (b, 0#64) Lanes.lowQ).1 = a := rfl
  have high (a b : Word) : (Lanes.apply (a, 0#64) (b, 0#64) Lanes.lowQ).2 = b := rfl
  simp only [low, high,
    show r 4 + 18446744073709550824#64 = r 4 - 792#64 by bv_decide,
    show r 4 + 18446744073709550712#64 = r 4 - 904#64 by bv_decide,
    show r 4 + 18446744073709550720#64 = r 4 - 896#64 by bv_decide,
    show r 4 + 18446744073709550808#64 = r 4 - 808#64 by bv_decide]
  obtain ⟨fin, at_f⟩ : ∃ x, x = storeLE 8 (storeLE 8 (storeLE 8 mid (r 4 - 792#64) 16502256#64)
      (r 4 - 904#64) 16502216#64) (r 4 - 896#64) 16501776#64 := ⟨_, rfl⟩
  rw [← at_f]
  have step : Changes [(r 4 - 904#64, 376)] mid fin := by
    rw [at_f]
    exact changes_store (changes_store (changes_store (fun _ _ => rfl)
      (show Part (r 4 - 792#64, 8) (r 4 - 904#64, 376) by region) (.head _) _)
      (show Part (r 4 - 904#64, 8) (r 4 - 904#64, 376) by region) (.head _) _)
      (show Part (r 4 - 896#64, 8) (r 4 - 904#64, 376) by region) (.head _) _
  have middle : Copy mid fin (r 4 - 840#64) (r 4 - 840#64) 16 := by
    have small : Changes [(r 4 - 904#64, 16), (r 4 - 792#64, 8)] mid fin := by
      rw [at_f]
      exact changes_store (changes_store (changes_store (fun _ _ => rfl)
        (show Part (r 4 - 792#64, 8) (r 4 - 792#64, 8) from .refl) (.tail _ (.head _)) _)
        (show Part (r 4 - 904#64, 8) (r 4 - 904#64, 16) by region) (.head _) _)
        (show Part (r 4 - 896#64, 8) (r 4 - 904#64, 16) by region) (.head _) _
    refine changes_copy small ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, by region⟩
  have far : Copy mid fin (r 4 - 752#64) (r 4 - 752#64) 224 := by
    have small : Changes [(r 4 - 904#64, 16), (r 4 - 792#64, 8)] mid fin := by
      rw [at_f]
      exact changes_store (changes_store (changes_store (fun _ _ => rfl)
        (show Part (r 4 - 792#64, 8) (r 4 - 792#64, 8) from .refl) (.tail _ (.head _)) _)
        (show Part (r 4 - 904#64, 8) (r 4 - 904#64, 16) by region) (.head _) _)
        (show Part (r 4 - 896#64, 8) (r 4 - 904#64, 16) by region) (.head _) _
    refine changes_copy small ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, by region⟩
  have string : readLE fin (r 4 - 808#64) 8 = readLE mid (r 4 - 808#64) 8 := by
    rw [at_f]
    x_fact
  clear at_f
  have object : H.Owned mid (r 4 - 904#64) 376 := state.owned (b := applyStream r) (by simp)
  have since : Since H [] [(r 4 - 904#64, 376)] 0 mid fin :=
    .changes step (List.forall_mem_singleton.mpr object)
  replace state := state.perm (as := applyStream r :: (sbs ++ dropRest r cs nbs rbs))
    (by
      dsimp only [dropRest]
      fail_perm)
  have used : RangesKept H (sbs ++ dropRest r cs nbs rbs) mid fin := by
    have ⟨⟨_, _, _, run⟩, _⟩ := id state
    have kept := TipRun.still (as := [applyStream r]) (X := [])
      (bs := (sbs ++ dropRest r cs nbs rbs) ++ verdictParts T.verdict us) run since (by simp)
      (List.forall_mem_singleton.mpr (.inr ⟨applyStream r, by simp, .refl⟩))
    exact kept.mono fun q mem => List.mem_append_left _ mem
  replace state := state.stored step (List.forall_mem_singleton.mpr
    ⟨(show Owned (reads p) (writes p) 8 (r 4 - 904#64, 376) by region).write, applyStream r,
      by simp, .refl⟩)
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have df' := df
  rcases place with ⟨none, short, at_⟩ | ⟨cap, one, fit, small, room, nonzero, mine, live, off⟩
  · subst none
    have inside : a = r 4 - 808#64 := by
      rw [at_]
      bv_decide
    x_run code'
    rw [ite_eq_left (show a = r 4 + 18446744073709550808#64 by rw [inside]; bv_decide)]
    refine next _ _ fin (by x_fact) (by x_keeps) (by x_fact) state ?_ middle far
    simpa using used
  · subst one
    have other : a ≠ r 4 + 18446744073709550808#64 := by
      rw [show r 4 + 18446744073709550808#64 = r 4 - 808#64 by bv_decide]
      exact fun same => heap_outside off (same.trans (by bv_decide))
    x_run code'
    rw [ite_eq_right other]
    have capacity : readLE fin (r 4 - 808#64) 8 = BitVec.ofNat 64 cap := by
      rw [string, ← room]
      congr 1
      bv_decide
    have before : H.block fin a (cap + 1) := since.blocks _ _ (by omega) nonzero live (by simp)
    unfold largeLimit at small
    have deep : H.Owned fin (applyDeep r).1 (applyDeep r).2 := by
      have ⟨⟨_, _, _, run⟩, _⟩ := id state
      exact run.run.node.owned _ (.head _)
    replace state := state.perm (as := (a, cap + 1) :: applyStream r :: dropRest r cs nbs rbs)
      (by
        dsimp only [dropRest]
        fail_perm)
    x_run code'
    obtain ⟨called, at_c⟩ : ∃ x, x = storeLE 8 fin (r 4 + 18446744073709550128#64)
        (coreAMD64ConnectTipBase + 1040#64) := ⟨_, rfl⟩
    have push : Changes [(r 4 - 1488#64, 8)] fin called := by
      rw [at_c, apply_pushed]
      exact changes_store (fun _ _ => rfl) .refl (.head _) _
    have below : Part (r 4 - 1488#64, 8) (applyDeep r) := by region
    have here : H.block called a (cap + 1) :=
      (Heap.same push (List.forall_mem_singleton.mpr (used_part deep below))).2.1 ▸ before
    have pushed : readLE called (r 4 - 1488#64) 8 = coreAMD64ConnectTipBase + 1040#64 := by
      rw [at_c, apply_pushed]
      x_fact
    have copy (a' : Word) (s' : Nat) (apart : Apart (r 4 - 1488#64, 8) (a', s')) :
        Copy fin called a' a' s' := changes_copy push (List.forall_mem_singleton.mpr apart)
    rw [show storeLE 8 fin (r 4 + 18446744073709550128#64) 4304336#64 = called from
      at_c.symm]
    have pushKept : RangesKept H (dropRest r cs nbs rbs) fin called := by
      have ⟨⟨_, _, _, run⟩, _⟩ := id state
      have mine (b : Word × Nat) (mem : b ∈ dropRest r cs nbs rbs) :=
        run.mine (b := b) (List.mem_append_left _ (.tail _ (.tail _ mem)))
      exact Since.settled (gone := []) (.changes push (List.forall_mem_singleton.mpr
        (used_part (run.run.node.owned _ (.head _)) below))) (by simp)
          (fun b mem => (mine b mem).1) fun b mem t other => by
            obtain rfl := List.mem_singleton.mp other
            exact ((mine b mem).2 _ (.head _)).mono below
    have state : ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W
        ((a, cap + 1) :: applyStream r :: dropRest r cs nbs rbs) n called := by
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
    have streamed : Copy called done (r 4 - 904#64) (r 4 - 904#64) 376 :=
      still.copies (applyStream r) (by simp)
    have carried (o j : Nat) (fit : o + j ≤ 376)
        (apart : Apart (r 4 - 1488#64, 8) (r 4 - 904#64 + BitVec.ofNat 64 o, j)) :
        Copy fin done (r 4 - 904#64 + BitVec.ofNat 64 o) (r 4 - 904#64 + BitVec.ofNat 64 o) j :=
      fun i lt => by
        have after := streamed (o + i) (by omega)
        rw [BitVec.ofNat_add, ← BitVec.add_assoc] at after
        exact after.trans (copy _ j apart i lt)
    refine next q _ done (by x_fact) (by x_keeps) (by x_fact) state
      (((used.mono fun q mem => List.mem_append_right _ mem).trans pushKept).trans
        (still.mono fun q mem => .tail _ mem)) ?_ ?_
    · have later := carried 64 16 (by omega) (by
        rw [show r 4 - 904#64 + BitVec.ofNat 64 64 = r 4 - 840#64 by bv_decide]
        region)
      rw [show r 4 - 904#64 + BitVec.ofNat 64 64 = r 4 - 840#64 by bv_decide] at later
      exact fun i lt => (later i lt).trans (middle i lt)
    · have later := carried 152 224 (by omega) (by
        rw [show r 4 - 904#64 + BitVec.ofNat 64 152 = r 4 - 752#64 by bv_decide]
        region)
      rw [show r 4 - 904#64 + BitVec.ofNat 64 152 = r 4 - 752#64 by bv_decide] at later
      exact fun i lt => (later i lt).trans (far i lt)

set_option maxRecDepth 65536 in
/-- The program returns the block of the copy of the message, if there is one. -/
private theorem leads_applyDropCopy
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W (ds ++ rest) n mid)
    (low : applyLow r ∈ rest) (u4 : u 4 = r 4 - 1480#64) (u5 : u 5 = r 4 - 8#64)
    (df : Forward u) (string : StringAt (user p) H (r 4 - 1160#64) ln ds mid)
    (next : ∀ q g' heap, q 4 = r 4 - 1480#64 → Keeps [3, 5, 12, 13, 14, 15] q u → Forward q →
      ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W rest n heap →
        RangesKept H rest mid heap →
          Leads p lib ⟨coreAMD64ConnectTipBase + 1189#64, q, g', heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 1154#64, u, g, mid, fs⟩ post := by
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  obtain ⟨size, a, ptr, ⟨none, short, at_⟩ | ⟨cap, one, fit, small, room, nonzero, mine, live,
    off⟩⟩ := string
  · subst none
    have inside : a = r 4 - 1144#64 := by
      rw [at_]
      bv_decide
    x_run code'
    rw [ite_eq_left (show a = r 4 + 18446744073709550472#64 by rw [inside]; bv_decide)]
    exact next _ _ mid (by x_fact) (by x_keeps) (by x_fact) (by simpa using state) (.refl ..)
  · subst one
    have other : a ≠ r 4 + 18446744073709550472#64 := by
      rw [show r 4 + 18446744073709550472#64 = r 4 - 1144#64 by bv_decide]
      exact fun same => heap_outside off (same.trans (by bv_decide))
    x_run code'
    rw [ite_eq_right other]
    have capacity : readLE mid (r 4 - 1144#64) 8 = BitVec.ofNat 64 cap := by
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
        (coreAMD64ConnectTipBase + 1189#64) := ⟨_, rfl⟩
    have push : Changes [(r 4 - 1488#64, 8)] mid called := by
      rw [at_c, apply_pushed]
      exact changes_store (fun _ _ => rfl) .refl (.head _) _
    have below : Part (r 4 - 1488#64, 8) (applyDeep r) := by region
    have here : H.block called a (cap + 1) :=
      (Heap.same push (List.forall_mem_singleton.mpr (used_part deep below))).2.1 ▸ live
    have pushed : readLE called (r 4 - 1488#64) 8 = coreAMD64ConnectTipBase + 1189#64 := by
      rw [at_c, apply_pushed]
      x_fact
    rw [show storeLE 8 mid (r 4 + 18446744073709550128#64) 4304485#64 = called from at_c.symm]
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
    exact next q _ done (by x_fact) (by x_keeps) (by x_fact) state
      (pushKept.trans (still.mono fun q mem => mem))

/-- The parts of the frame while the program moves the message, without the two strings. -/
private abbrev moveRest (r : Nat → Word) (nbs rbs : List (Word × Nat)) : List (Word × Nat) :=
  [applyHead r, applyList r] ++ (applyName r :: nbs) ++ (applyReason r :: rbs) ++
    [applyHash r, applyLow r, (r 4 - 1416#64, 128), (r 4 - 1128#64, 128), (r 4 - 912#64, 8),
      (r 4 - 528#64, 8), (r 4 - 1048568#64, 2608), applyStream r]

set_option maxHeartbeats 1000000 in
-- Three calls and the facts about five strings that the program carries over each of them.
set_option maxRecDepth 65536 in
/-- The program destroys the stream and moves the message into the string that it writes to the
log. -/
theorem leads_applyDrop
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W
      (formOwn r cs sbs nbs rbs) n mid)
    (regs : FailRegs r t u) (u12 : u 12 = 14#64) (u13 : u 13 = 12675033#64)
    (u14 : u 14 = r 4 - 1256#64)
    (copied : readLE mid (r 4 - 1448#64) 8 = r 4 - 1160#64)
    (sso : readLE mid (r 4 - 1440#64) 8 = r 4 - 1176#64)
    (string : StringAt (user p) H (r 4 - 1160#64) cn cs mid)
    (stream : StreamAt (user p) H lang (r 4 - 904#64) sbs mid)
    (spilled : readLE mid (r 4 - 1424#64) 8 = r 4 - 1224#64)
    (empty : StringAt (user p) H (r 4 - 1192#64) 0 [] mid)
    (name : StringAt (user p) H (r 4 - 1256#64) ln nbs mid)
    (text : StringAt (user p) H (r 4 - 1224#64) lr rbs mid)
    (enough : n + 3 * c ≤ applyRoom c z)
    (next : ∀ q g' heap es, FailRegs r t q → q 12 = 14#64 → q 13 = 12675033#64 →
      q 14 = r 4 - 1256#64 → readLE heap (r 4 - 1440#64) 8 = r 4 - 1176#64 →
        readLE heap (r 4 - 1424#64) 8 = r 4 - 1224#64 →
        StringAt (user p) H (r 4 - 1192#64) cn es heap →
          StringAt (user p) H (r 4 - 1256#64) ln nbs heap →
            StringAt (user p) H (r 4 - 1224#64) lr rbs heap →
              ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W (es ++ failOwn r nbs rbs)
                (n + 3 * c) heap →
                  Leads p lib ⟨coreAMD64ConnectTipBase + 1189#64, q, g', heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 956#64, u, g, mid, fs⟩ post := by
  have ⟨u4, u5, u3, u15, df⟩ := regs
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  obtain ⟨⟨ls, inner⟩, voice, ⟨one, two, three⟩, apart⟩ := stream
  have inner : StringAt (user p) H (r 4 - 824#64) ls sbs mid := by
    rwa [show r 4 - 904#64 + 80#64 = r 4 - 824#64 by bv_decide] at inner
  refine leads_applyDropText entry state u4 u5 df inner
    fun q g' heap q4 saves forward state used middle far => ?_
  replace string : StringAt (user p) H (r 4 - 1160#64) cn cs heap :=
    string.settled (used.copies (applyCopy r) (by simp [dropRest]))
      fun d j pos nonzero mem => used.blocks d j pos nonzero (by simp [dropRest, mem])
  replace empty : StringAt (user p) H (r 4 - 1192#64) 0 [] heap :=
    empty.settled (used.copies (applyText r) (by simp [dropRest]))
      fun _ _ _ _ mem => absurd mem (List.not_mem_nil)
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs heap :=
    name.settled (used.copies (applyName r) (by simp [dropRest]))
      fun d j pos nonzero mem => used.blocks d j pos nonzero (by simp [dropRest, mem])
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs heap :=
    text.settled (used.copies (applyReason r) (by simp [dropRest]))
      fun d j pos nonzero mem => used.blocks d j pos nonzero (by simp [dropRest, mem])
  have low : Copy mid heap (r 4 - 1480#64) (r 4 - 1480#64) 64 :=
    used.copies (applyLow r) (by simp [dropRest])
  have carry (a : Nat) (fit : a ≤ 56) :
      readLE heap (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 =
        readLE mid (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 :=
    read_copied fun i lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact low (a + i) (by omega)
  replace copied : readLE heap (r 4 - 1448#64) 8 = r 4 - 1160#64 := by
    rw [show r 4 - 1448#64 = r 4 - 1480#64 + BitVec.ofNat 64 32 by bv_decide] at copied ⊢
    exact (carry 32 (by omega)).trans copied
  replace sso : readLE heap (r 4 - 1440#64) 8 = r 4 - 1176#64 := by
    rw [show r 4 - 1440#64 = r 4 - 1480#64 + BitVec.ofNat 64 40 by bv_decide] at sso ⊢
    exact (carry 40 (by omega)).trans sso
  replace spilled : readLE heap (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide] at spilled ⊢
    exact (carry 56 (by omega)).trans spilled
  clear carry low used
  replace voice : readLE heap (r 4 - 840#64) 8 = lang := by
    refine (read_copied (fun i lt => middle i (by omega))).trans ?_
    rwa [show r 4 - 904#64 + 64#64 = r 4 - 840#64 by bv_decide] at voice
  have part (a : Nat) (fit : a + 8 ≤ 224) :
      readLE heap (r 4 - 752#64 + BitVec.ofNat 64 a) 8 =
        readLE mid (r 4 - 752#64 + BitVec.ofNat 64 a) 8 :=
    read_copied fun i lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact far (a + i) (by omega)
  replace one : readLE heap (r 4 - 752#64) 8 = 0#64 := by
    have same := part 0 (by omega)
    rw [show r 4 - 752#64 + BitVec.ofNat 64 0 = r 4 - 752#64 by simp] at same
    rw [show r 4 - 904#64 + 112#64 + 40#64 = r 4 - 752#64 by bv_decide] at one
    exact same.trans one
  replace two : readLE heap (r 4 - 592#64) 8 = r 4 - 728#64 := by
    have same := part 160 (by omega)
    rw [show r 4 - 752#64 + BitVec.ofNat 64 160 = r 4 - 592#64 by bv_decide] at same
    rw [show r 4 - 904#64 + 112#64 + 200#64 = r 4 - 592#64 by bv_decide,
      show r 4 - 904#64 + 112#64 + 64#64 = r 4 - 728#64 by bv_decide] at two
    exact same.trans two
  replace three : readLE heap (r 4 - 584#64) 8 = lang := by
    have same := part 168 (by omega)
    rw [show r 4 - 752#64 + BitVec.ofNat 64 168 = r 4 - 584#64 by bv_decide] at same
    rw [show r 4 - 904#64 + 112#64 + 208#64 = r 4 - 584#64 by bv_decide] at three
    exact same.trans three
  clear part middle far
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have q5 : q 5 = r 4 - 8#64 := by x_fact
  x_run code'
  simp only [show r 4 + 18446744073709550720#64 = r 4 - 896#64 by bv_decide]
  have objects := And.intro
    (state.owned (b := applyStream r) (by simp [dropRest]))
    (And.intro (state.owned (b := applyCopy r) (by simp [dropRest]))
      (And.intro (state.owned (b := applyText r) (by simp [dropRest]))
        (And.intro (state.owned (b := applyName r) (by simp [dropRest]))
          (state.owned (b := applyReason r) (by simp [dropRest])))))
  obtain ⟨ownStream, ownCopy, ownText, ownName, ownReason⟩ := objects
  have stored := state.stored (S := [(r 4 - 896#64, 8)])
    (heap := storeLE 8 heap (r 4 - 896#64) 16503792#64)
    (changes_store (fun _ _ => rfl) .refl (.head _) _)
    (List.forall_mem_singleton.mpr
      ⟨(show Owned (reads p) (writes p) 8 (r 4 - 896#64, 8) by region).write, applyStream r,
        by simp [dropRest], by region⟩)
  obtain ⟨saved, at_s⟩ : ∃ x, x = storeLE 8 heap (r 4 - 896#64) 16503792#64 := ⟨_, rfl⟩
  rw [← at_s] at stored ⊢
  have change : Changes [(r 4 - 896#64, 8)] heap saved := by
    rw [at_s]
    exact changes_store (fun _ _ => rfl) .refl (.head _) _
  clear at_s
  have since : Since H [] [(r 4 - 896#64, 8)] 0 heap saved :=
    .changes change (List.forall_mem_singleton.mpr
      (used_part ownStream (show Part (r 4 - 896#64, 8) (r 4 - 904#64, 376) by region)))
  have gap (q : Word × Nat) (one : Apart (r 4 - 896#64, 8) q) :
      ∀ s ∈ [(r 4 - 896#64, 8)], Apart s q := List.forall_mem_singleton.mpr one
  replace string : StringAt (user p) H (r 4 - 1160#64) cn cs saved :=
    string.since since ownCopy (gap _ (by region))
  replace empty : StringAt (user p) H (r 4 - 1192#64) 0 [] saved :=
    empty.since since ownText (gap _ (by region))
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs saved :=
    name.since since ownName (gap _ (by region))
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs saved :=
    text.since since ownReason (gap _ (by region))
  have same (a : Word) (apart : Apart (r 4 - 896#64, 8) (a, 8)) :
      readLE saved a 8 = readLE heap a 8 := read_copied (changes_copy change (gap _ apart))
  replace copied := (same _ (show Apart (r 4 - 896#64, 8) (r 4 - 1448#64, 8) by region)).trans
    copied
  replace sso := (same _ (show Apart (r 4 - 896#64, 8) (r 4 - 1440#64, 8) by region)).trans sso
  replace spilled := (same _ (show Apart (r 4 - 896#64, 8) (r 4 - 1424#64, 8) by region)).trans
    spilled
  replace voice := (same _ (show Apart (r 4 - 896#64, 8) (r 4 - 840#64, 8) by region)).trans
    voice
  replace one := (same _ (show Apart (r 4 - 896#64, 8) (r 4 - 752#64, 8) by region)).trans one
  replace two := (same _ (show Apart (r 4 - 896#64, 8) (r 4 - 592#64, 8) by region)).trans two
  replace three := (same _ (show Apart (r 4 - 896#64, 8) (r 4 - 584#64, 8) by region)).trans
    three
  clear same gap since change ownStream ownCopy ownText ownName ownReason
  refine leads_applyPush entry stored (by simp [dropRest]) rfl
    fun out ready pushed back used => ?_
  replace string : StringAt (user p) H (r 4 - 1160#64) cn cs out :=
    string.settled (used.copies (applyCopy r) (by simp [dropRest]))
      fun d j pos nonzero mem => used.blocks d j pos nonzero (by simp [dropRest, mem])
  replace empty : StringAt (user p) H (r 4 - 1192#64) 0 [] out :=
    empty.settled (used.copies (applyText r) (by simp [dropRest]))
      fun _ _ _ _ mem => absurd mem (List.not_mem_nil)
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs out :=
    name.settled (used.copies (applyName r) (by simp [dropRest]))
      fun d j pos nonzero mem => used.blocks d j pos nonzero (by simp [dropRest, mem])
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs out :=
    text.settled (used.copies (applyReason r) (by simp [dropRest]))
      fun d j pos nonzero mem => used.blocks d j pos nonzero (by simp [dropRest, mem])
  have streamed : Copy saved out (r 4 - 904#64) (r 4 - 904#64) 376 :=
    used.copies (applyStream r) (by simp [dropRest])
  have field (o : Nat) (fit : o + 8 ≤ 376) :
      readLE out (r 4 - 904#64 + BitVec.ofNat 64 o) 8 =
        readLE saved (r 4 - 904#64 + BitVec.ofNat 64 o) 8 :=
    read_copied fun i lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact streamed (o + i) (by omega)
  replace voice : readLE out (r 4 - 840#64) 8 = lang := by
    rw [show r 4 - 840#64 = r 4 - 904#64 + BitVec.ofNat 64 64 by bv_decide] at voice ⊢
    exact (field 64 (by omega)).trans voice
  replace one : readLE out (r 4 - 752#64) 8 = 0#64 := by
    rw [show r 4 - 752#64 = r 4 - 904#64 + BitVec.ofNat 64 152 by bv_decide] at one ⊢
    exact (field 152 (by omega)).trans one
  replace two : readLE out (r 4 - 592#64) 8 = r 4 - 728#64 := by
    rw [show r 4 - 592#64 = r 4 - 904#64 + BitVec.ofNat 64 312 by bv_decide] at two ⊢
    exact (field 312 (by omega)).trans two
  replace three : readLE out (r 4 - 584#64) 8 = lang := by
    rw [show r 4 - 584#64 = r 4 - 904#64 + BitVec.ofNat 64 320 by bv_decide] at three ⊢
    exact (field 320 (by omega)).trans three
  have carry (a : Nat) (fit : a ≤ 56) :
      readLE out (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 =
        readLE saved (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 :=
    read_copied fun i lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact pushed (a + i) (by omega)
  replace copied : readLE out (r 4 - 1448#64) 8 = r 4 - 1160#64 := by
    rw [show r 4 - 1448#64 = r 4 - 1480#64 + BitVec.ofNat 64 32 by bv_decide] at copied ⊢
    exact (carry 32 (by omega)).trans copied
  replace sso : readLE out (r 4 - 1440#64) 8 = r 4 - 1176#64 := by
    rw [show r 4 - 1440#64 = r 4 - 1480#64 + BitVec.ofNat 64 40 by bv_decide] at sso ⊢
    exact (carry 40 (by omega)).trans sso
  replace spilled : readLE out (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide] at spilled ⊢
    exact (carry 56 (by omega)).trans spilled
  clear carry pushed field streamed
  refine leads_applyCall (X := [applyStream r]) (rest := dropRest r cs nbs rbs)
    entry (ret := coreAMD64ConnectTipBase + 1066#64) ready (by simp) (by simp [dropRest])
      (by x_fact) (by x_fact) back (by unfold Canonical; decide) (by omega)
      (fun _ _ _ tip => entry.logs.drops (a := r 4 - 840#64) tip (by region) (by region) voice
        (by x_fact))
      (fun _ _ _ _ h => by
        obtain ⟨_, same, _⟩ := h
        exact same ▸ List.pairwise_singleton _ _)
      fun fa q2 g2 E out2 q24 saves2 forward2 copy2 result dropped still2 => ?_
  obtain ⟨phase, rfl, kept2⟩ := result
  subst phase
  replace string : StringAt (user p) H (r 4 - 1160#64) cn cs out2 :=
    string.settled (still2.copies (applyCopy r) (by simp [dropRest]))
      fun d j pos nonzero mem => still2.blocks d j pos nonzero (by simp [dropRest, mem])
  replace empty : StringAt (user p) H (r 4 - 1192#64) 0 [] out2 :=
    empty.settled (still2.copies (applyText r) (by simp [dropRest]))
      fun _ _ _ _ mem => absurd mem (List.not_mem_nil)
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs out2 :=
    name.settled (still2.copies (applyName r) (by simp [dropRest]))
      fun d j pos nonzero mem => still2.blocks d j pos nonzero (by simp [dropRest, mem])
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs out2 :=
    text.settled (still2.copies (applyReason r) (by simp [dropRest]))
      fun d j pos nonzero mem => still2.blocks d j pos nonzero (by simp [dropRest, mem])
  have field (o : Nat) (fit : o + 8 ≤ 376) :
      readLE out2 (r 4 - 904#64 + BitVec.ofNat 64 o) 8 =
        readLE out (r 4 - 904#64 + BitVec.ofNat 64 o) 8 :=
    read_copied fun i lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact kept2 (o + i) (by omega)
  replace one : readLE out2 (r 4 - 752#64) 8 = 0#64 := by
    rw [show r 4 - 752#64 = r 4 - 904#64 + BitVec.ofNat 64 152 by bv_decide] at one ⊢
    exact (field 152 (by omega)).trans one
  replace two : readLE out2 (r 4 - 592#64) 8 = r 4 - 728#64 := by
    rw [show r 4 - 592#64 = r 4 - 904#64 + BitVec.ofNat 64 312 by bv_decide] at two ⊢
    exact (field 312 (by omega)).trans two
  replace three : readLE out2 (r 4 - 584#64) 8 = lang := by
    rw [show r 4 - 584#64 = r 4 - 904#64 + BitVec.ofNat 64 320 by bv_decide] at three ⊢
    exact (field 320 (by omega)).trans three
  have carry (a : Nat) (fit : a ≤ 56) :
      readLE out2 (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 =
        readLE out (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 :=
    read_copied fun i lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact copy2 (a + i) (by omega)
  replace copied : readLE out2 (r 4 - 1448#64) 8 = r 4 - 1160#64 := by
    rw [show r 4 - 1448#64 = r 4 - 1480#64 + BitVec.ofNat 64 32 by bv_decide] at copied ⊢
    exact (carry 32 (by omega)).trans copied
  replace sso : readLE out2 (r 4 - 1440#64) 8 = r 4 - 1176#64 := by
    rw [show r 4 - 1440#64 = r 4 - 1480#64 + BitVec.ofNat 64 40 by bv_decide] at sso ⊢
    exact (carry 40 (by omega)).trans sso
  replace spilled : readLE out2 (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide] at spilled ⊢
    exact (carry 56 (by omega)).trans spilled
  clear carry field copy2 kept2
  have words := entry.words
  have ⟨_, later⟩ := dropped.base entry.ready.later
  have listShown : RV64.Span (reads p) 16502168#64 8 := words.list.1.shown.read
  have secondShown : RV64.Span (reads p) 16502176#64 8 := words.second.1.shown.read
  have shiftShown : RV64.Span (reads p) 16502080#64 8 := words.shift.1.shown.read
  have listValue : readLE out2 16502168#64 8 = 16502104#64 :=
    (words.list.1.first later 8 (Nat.le_refl 8)).trans words.list.2
  have secondValue : readLE out2 16502176#64 8 = 16502144#64 :=
    (words.second.1.first later 8 (Nat.le_refl 8)).trans words.second.2
  have shiftValue : readLE out2 16502080#64 8 = 112#64 :=
    (words.shift.1.first later 8 (Nat.le_refl 8)).trans words.shift.2
  have code' := (entry.act.frozen later) .connectTip
  have q25 : q2 5 = r 4 - 8#64 := by x_fact
  x_run code' 1094
  simp only [show r 4 + 18446744073709550712#64 = r 4 - 904#64 by bv_decide]
  have ownStream : H.Owned out2 (r 4 - 904#64) 376 :=
    dropped.owned (b := applyStream r) (by simp)
  have first := dropped.stored (S := [(r 4 - 904#64, 8)])
    (heap := storeLE 8 out2 (r 4 - 904#64) 16502104#64)
    (changes_store (fun _ _ => rfl) .refl (.head _) _)
    (List.forall_mem_singleton.mpr
      ⟨(show Owned (reads p) (writes p) 8 (r 4 - 904#64, 8) by region).write, applyStream r,
        by simp, by region⟩)
  obtain ⟨one_, at_1⟩ : ∃ x, x = storeLE 8 out2 (r 4 - 904#64) 16502104#64 := ⟨_, rfl⟩
  rw [← at_1] at first ⊢
  have ⟨_, later1⟩ := first.base entry.ready.later
  have shiftValue1 : readLE one_ 16502080#64 8 = 112#64 :=
    (words.shift.1.first later1 8 (Nat.le_refl 8)).trans words.shift.2
  have code' := (entry.act.frozen later1) .connectTip
  x_run code'
  simp only [show r 4 + 18446744073709550824#64 = r 4 - 792#64 by bv_decide]
  replace ownStream : H.Owned out2 (r 4 - 904#64) 376 := ownStream
  have ownCopy : H.Owned out2 (r 4 - 1160#64) 32 := dropped.owned (b := applyCopy r) (by simp)
  have ownText : H.Owned out2 (r 4 - 1192#64) 32 := dropped.owned (b := applyText r) (by simp)
  have ownName : H.Owned out2 (r 4 - 1256#64) 32 := dropped.owned (b := applyName r) (by simp)
  have ownReason : H.Owned out2 (r 4 - 1224#64) 32 :=
    dropped.owned (b := applyReason r) (by simp)
  have change1 : Changes [(r 4 - 904#64, 8)] out2 one_ := by
    rw [at_1]
    exact changes_store (fun _ _ => rfl) .refl (.head _) _
  have second := first.stored (S := [(r 4 - 792#64, 8)])
    (heap := storeLE 8 (storeLE 8 one_ (r 4 - 792#64) 16502144#64) (r 4 - 792#64) 16497632#64)
    ((changes_store (fun _ _ => rfl) .refl (.head _) _).trans
      (changes_store (fun _ _ => rfl) .refl (.head _) _))
    (List.forall_mem_singleton.mpr
      ⟨(show Owned (reads p) (writes p) 8 (r 4 - 792#64, 8) by region).write, applyStream r,
        by simp, by region⟩)
  obtain ⟨two_, at_2⟩ : ∃ x, x = storeLE 8 (storeLE 8 one_ (r 4 - 792#64) 16502144#64)
    (r 4 - 792#64) 16497632#64 := ⟨_, rfl⟩
  rw [← at_2] at second ⊢
  have change2 : Changes [(r 4 - 792#64, 8)] one_ two_ := by
    rw [at_2]
    exact (changes_store (fun _ _ => rfl) .refl (.head _) _).trans
      (changes_store (fun _ _ => rfl) .refl (.head _) _)
  clear at_1 at_2
  have both : Changes [(r 4 - 904#64, 8), (r 4 - 792#64, 8)] out2 two_ :=
    (change1.mono (fun _ h => by
      rw [List.mem_singleton.mp h]
      exact .head _)).trans (change2.mono (fun _ h => by
      rw [List.mem_singleton.mp h]
      exact .tail _ (.head _)))
  have since : Since H [] [(r 4 - 904#64, 8), (r 4 - 792#64, 8)] 0 out2 two_ :=
    .changes both (List.forall_mem_cons.mpr
      ⟨used_part ownStream (show Part (r 4 - 904#64, 8) (r 4 - 904#64, 376) by region),
        List.forall_mem_singleton.mpr
          (used_part ownStream (show Part (r 4 - 792#64, 8) (r 4 - 904#64, 376) by region))⟩)
  have gap (q : Word × Nat) (one : Apart (r 4 - 904#64, 8) q) (other : Apart (r 4 - 792#64, 8) q) :
      ∀ s ∈ [(r 4 - 904#64, 8), (r 4 - 792#64, 8)], Apart s q :=
    List.forall_mem_cons.mpr ⟨one, List.forall_mem_singleton.mpr other⟩
  replace string : StringAt (user p) H (r 4 - 1160#64) cn cs two_ :=
    string.since since ownCopy (gap _ (by region) (by region))
  replace empty : StringAt (user p) H (r 4 - 1192#64) 0 [] two_ :=
    empty.since since ownText (gap _ (by region) (by region))
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs two_ :=
    name.since since ownName (gap _ (by region) (by region))
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs two_ :=
    text.since since ownReason (gap _ (by region) (by region))
  have same (a : Word) (one : Apart (r 4 - 904#64, 8) (a, 8))
      (other : Apart (r 4 - 792#64, 8) (a, 8)) : readLE two_ a 8 = readLE out2 a 8 :=
    read_copied (changes_copy both (gap _ one other))
  replace copied := (same _ (show Apart (r 4 - 904#64, 8) (r 4 - 1448#64, 8) by region)
    (by region)).trans copied
  replace sso := (same _ (show Apart (r 4 - 904#64, 8) (r 4 - 1440#64, 8) by region)
    (by region)).trans sso
  replace spilled := (same _ (show Apart (r 4 - 904#64, 8) (r 4 - 1424#64, 8) by region)
    (by region)).trans spilled
  replace one := (same _ (show Apart (r 4 - 904#64, 8) (r 4 - 752#64, 8) by region)
    (by region)).trans one
  replace two := (same _ (show Apart (r 4 - 904#64, 8) (r 4 - 592#64, 8) by region)
    (by region)).trans two
  replace three := (same _ (show Apart (r 4 - 904#64, 8) (r 4 - 584#64, 8) by region)
    (by region)).trans three
  clear same gap since both change1 change2 ownStream ownCopy ownText ownName ownReason
  refine leads_applyPush entry second (by simp) rfl fun out3 ready3 pushed3 back3 used3 => ?_
  replace string : StringAt (user p) H (r 4 - 1160#64) cn cs out3 :=
    string.settled (used3.copies (applyCopy r) (by simp))
      fun d j pos nonzero mem => used3.blocks d j pos nonzero (by simp [mem])
  replace empty : StringAt (user p) H (r 4 - 1192#64) 0 [] out3 :=
    empty.settled (used3.copies (applyText r) (by simp))
      fun _ _ _ _ mem => absurd mem (List.not_mem_nil)
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs out3 :=
    name.settled (used3.copies (applyName r) (by simp))
      fun d j pos nonzero mem => used3.blocks d j pos nonzero (by simp [mem])
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs out3 :=
    text.settled (used3.copies (applyReason r) (by simp))
      fun d j pos nonzero mem => used3.blocks d j pos nonzero (by simp [mem])
  have streamed : Copy two_ out3 (r 4 - 904#64) (r 4 - 904#64) 376 :=
    used3.copies (applyStream r) (by simp)
  have field (o : Nat) (fit : o + 8 ≤ 376) :
      readLE out3 (r 4 - 904#64 + BitVec.ofNat 64 o) 8 =
        readLE two_ (r 4 - 904#64 + BitVec.ofNat 64 o) 8 :=
    read_copied fun i lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact streamed (o + i) (by omega)
  replace one : readLE out3 (r 4 - 752#64) 8 = 0#64 := by
    rw [show r 4 - 752#64 = r 4 - 904#64 + BitVec.ofNat 64 152 by bv_decide] at one ⊢
    exact (field 152 (by omega)).trans one
  replace two : readLE out3 (r 4 - 592#64) 8 = r 4 - 728#64 := by
    rw [show r 4 - 592#64 = r 4 - 904#64 + BitVec.ofNat 64 312 by bv_decide] at two ⊢
    exact (field 312 (by omega)).trans two
  replace three : readLE out3 (r 4 - 584#64) 8 = lang := by
    rw [show r 4 - 584#64 = r 4 - 904#64 + BitVec.ofNat 64 320 by bv_decide] at three ⊢
    exact (field 320 (by omega)).trans three
  have carry (a : Nat) (fit : a ≤ 56) :
      readLE out3 (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 =
        readLE two_ (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 :=
    read_copied fun i lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact pushed3 (a + i) (by omega)
  replace copied : readLE out3 (r 4 - 1448#64) 8 = r 4 - 1160#64 := by
    rw [show r 4 - 1448#64 = r 4 - 1480#64 + BitVec.ofNat 64 32 by bv_decide] at copied ⊢
    exact (carry 32 (by omega)).trans copied
  replace sso : readLE out3 (r 4 - 1440#64) 8 = r 4 - 1176#64 := by
    rw [show r 4 - 1440#64 = r 4 - 1480#64 + BitVec.ofNat 64 40 by bv_decide] at sso ⊢
    exact (carry 40 (by omega)).trans sso
  replace spilled : readLE out3 (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide] at spilled ⊢
    exact (carry 56 (by omega)).trans spilled
  have ios : IosAt lang (r 4 - 792#64) out3 := by
    refine ⟨?_, ?_, ?_⟩
    · rwa [show r 4 - 792#64 + 40#64 = r 4 - 752#64 by bv_decide]
    · rwa [show r 4 - 792#64 + 200#64 = r 4 - 592#64 by bv_decide,
        show r 4 - 792#64 + 64#64 = r 4 - 728#64 by bv_decide]
    · rwa [show r 4 - 792#64 + 208#64 = r 4 - 584#64 by bv_decide]
  clear carry pushed3 field streamed
  refine leads_applyCall (X := [applyStream r]) (rest := dropRest r cs nbs rbs)
    entry (ret := coreAMD64ConnectTipBase + 1125#64) ready3 (by simp) (by simp [dropRest])
      (by x_fact) (by x_fact) back3 (by unfold Canonical; decide) (by omega)
      (fun _ _ _ tip => entry.logs.ends (a := r 4 - 792#64) tip (by region) (by region) ios
        (by x_fact))
      (fun _ _ _ _ h => h.2.1 ▸ List.pairwise_singleton _ _)
      fun fb q3 g3 E out4 q34 saves3 forward3 copy3 result ended still3 => ?_
  obtain ⟨phase, rfl, -⟩ := result
  subst phase
  replace string : StringAt (user p) H (r 4 - 1160#64) cn cs out4 :=
    string.settled (still3.copies (applyCopy r) (by simp [dropRest]))
      fun d j pos nonzero mem => still3.blocks d j pos nonzero (by simp [dropRest, mem])
  replace empty : StringAt (user p) H (r 4 - 1192#64) 0 [] out4 :=
    empty.settled (still3.copies (applyText r) (by simp [dropRest]))
      fun _ _ _ _ mem => absurd mem (List.not_mem_nil)
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs out4 :=
    name.settled (still3.copies (applyName r) (by simp [dropRest]))
      fun d j pos nonzero mem => still3.blocks d j pos nonzero (by simp [dropRest, mem])
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs out4 :=
    text.settled (still3.copies (applyReason r) (by simp [dropRest]))
      fun d j pos nonzero mem => still3.blocks d j pos nonzero (by simp [dropRest, mem])
  have carry (a : Nat) (fit : a ≤ 56) :
      readLE out4 (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 =
        readLE out3 (r 4 - 1480#64 + BitVec.ofNat 64 a) 8 :=
    read_copied fun i lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact copy3 (a + i) (by omega)
  replace copied : readLE out4 (r 4 - 1448#64) 8 = r 4 - 1160#64 := by
    rw [show r 4 - 1448#64 = r 4 - 1480#64 + BitVec.ofNat 64 32 by bv_decide] at copied ⊢
    exact (carry 32 (by omega)).trans copied
  replace sso : readLE out4 (r 4 - 1440#64) 8 = r 4 - 1176#64 := by
    rw [show r 4 - 1440#64 = r 4 - 1480#64 + BitVec.ofNat 64 40 by bv_decide] at sso ⊢
    exact (carry 40 (by omega)).trans sso
  replace spilled : readLE out4 (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide] at spilled ⊢
    exact (carry 56 (by omega)).trans spilled
  clear carry copy3
  have ⟨_, later3⟩ := ended.base entry.ready.later
  have code' := (entry.act.frozen later3) .connectTip
  have q35 : q3 5 = r 4 - 8#64 := by x_fact
  x_run code'
  simp only [show r 4 + 18446744073709550184#64 = r 4 - 1432#64 by bv_decide,
    show r 4 + 18446744073709550424#64 = r 4 - 1192#64 by bv_decide]
  have ownCopy : H.Owned out4 (r 4 - 1160#64) 32 := ended.owned (b := applyCopy r) (by simp)
  have ownText : H.Owned out4 (r 4 - 1192#64) 32 := ended.owned (b := applyText r) (by simp)
  have ownName : H.Owned out4 (r 4 - 1256#64) 32 := ended.owned (b := applyName r) (by simp)
  have ownReason : H.Owned out4 (r 4 - 1224#64) 32 :=
    ended.owned (b := applyReason r) (by simp)
  have ownLow : H.Owned out4 (r 4 - 1480#64) 64 := ended.owned (b := applyLow r) (by simp)
  have third := ended.stored (S := [(r 4 - 1432#64, 8)])
    (heap := storeLE 8 out4 (r 4 - 1432#64) (r 4 - 1192#64))
    (changes_store (fun _ _ => rfl) .refl (.head _) _)
    (List.forall_mem_singleton.mpr
      ⟨(show Owned (reads p) (writes p) 8 (r 4 - 1432#64, 8) by region).write, applyLow r,
        by simp, by region⟩)
  obtain ⟨three_, at_3⟩ : ∃ x, x = storeLE 8 out4 (r 4 - 1432#64) (r 4 - 1192#64) := ⟨_, rfl⟩
  rw [← at_3] at third ⊢
  have change : Changes [(r 4 - 1432#64, 8)] out4 three_ := by
    rw [at_3]
    exact changes_store (fun _ _ => rfl) .refl (.head _) _
  clear at_3
  have since : Since H [] [(r 4 - 1432#64, 8)] 0 out4 three_ :=
    .changes change (List.forall_mem_singleton.mpr
      (used_part ownLow (show Part (r 4 - 1432#64, 8) (r 4 - 1480#64, 64) by region)))
  have gap (q : Word × Nat) (one : Apart (r 4 - 1432#64, 8) q) :
      ∀ s ∈ [(r 4 - 1432#64, 8)], Apart s q := List.forall_mem_singleton.mpr one
  replace string : StringAt (user p) H (r 4 - 1160#64) cn cs three_ :=
    string.since since ownCopy (gap _ (by region))
  replace empty : StringAt (user p) H (r 4 - 1192#64) 0 [] three_ :=
    empty.since since ownText (gap _ (by region))
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs three_ :=
    name.since since ownName (gap _ (by region))
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs three_ :=
    text.since since ownReason (gap _ (by region))
  have same (a : Word) (apart : Apart (r 4 - 1432#64, 8) (a, 8)) :
      readLE three_ a 8 = readLE out4 a 8 := read_copied (changes_copy change (gap _ apart))
  replace spilled := (same _ (show Apart (r 4 - 1432#64, 8) (r 4 - 1424#64, 8) by region)).trans
    spilled
  replace sso := (same _ (show Apart (r 4 - 1432#64, 8) (r 4 - 1440#64, 8) by region)).trans sso
  clear same gap since change ownCopy ownText ownName ownReason ownLow
  refine leads_applyPush entry third (by simp) rfl fun out5 ready5 pushed5 back5 used5 => ?_
  replace string : StringAt (user p) H (r 4 - 1160#64) cn cs out5 :=
    string.settled (used5.copies (applyCopy r) (by simp))
      fun d j pos nonzero mem => used5.blocks d j pos nonzero (by simp [mem])
  replace empty : StringAt (user p) H (r 4 - 1192#64) 0 [] out5 :=
    empty.settled (used5.copies (applyText r) (by simp))
      fun _ _ _ _ mem => absurd mem (List.not_mem_nil)
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs out5 :=
    name.settled (used5.copies (applyName r) (by simp))
      fun d j pos nonzero mem => used5.blocks d j pos nonzero (by simp [mem])
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs out5 :=
    text.settled (used5.copies (applyReason r) (by simp))
      fun d j pos nonzero mem => used5.blocks d j pos nonzero (by simp [mem])
  replace spilled : readLE out5 (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide] at spilled ⊢
    refine (read_copied (fun i lt => ?_)).trans spilled
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact pushed5 (56 + i) (by omega)
  replace sso : readLE out5 (r 4 - 1440#64) 8 = r 4 - 1176#64 := by
    rw [show r 4 - 1440#64 = r 4 - 1480#64 + BitVec.ofNat 64 40 by bv_decide] at sso ⊢
    refine (read_copied (fun i lt => ?_)).trans sso
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact pushed5 (40 + i) (by omega)
  have textOwned : Owned (reads p) (writes p) 8 (r 4 - 1192#64, 32) := by region
  have copyOwned : Owned (reads p) (writes p) 8 (r 4 - 1160#64, 32) := by region
  refine leads_applyCall (X := applyText r :: applyCopy r :: cs) (rest := moveRest r nbs rbs)
    entry (ret := coreAMD64ConnectTipBase + 1154#64) ready5
      (by
        dsimp only [dropRest, moveRest]
        fail_perm)
      (by simp [moveRest]) (by x_fact) (by x_fact) back5 (by unfold Canonical; decide) (by omega)
      (fun _ _ _ tip => entry.logs.moves (a := r 4 - 1192#64) (b := r 4 - 1160#64) tip textOwned
        copyOwned empty string (by x_fact) (by x_fact))
      (fun _ _ _ _ h => by
        obtain ⟨_, _, _, _, rfl, _, _, pair⟩ := h
        exact pair)
      fun fc q4' g4 E out6 q44 saves4 forward4 copy4 result moved still4 => ?_
  obtain ⟨phase, k, es, ds, rfl, message, left, -⟩ := result
  subst phase
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs out6 :=
    name.settled (still4.copies (applyName r) (by simp [moveRest]))
      fun d j pos nonzero mem => still4.blocks d j pos nonzero (by simp [moveRest, mem])
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs out6 :=
    text.settled (still4.copies (applyReason r) (by simp [moveRest]))
      fun d j pos nonzero mem => still4.blocks d j pos nonzero (by simp [moveRest, mem])
  replace spilled : readLE out6 (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide] at spilled ⊢
    refine (read_copied (fun i lt => ?_)).trans spilled
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact copy4 (56 + i) (by omega)
  replace sso : readLE out6 (r 4 - 1440#64) 8 = r 4 - 1176#64 := by
    rw [show r 4 - 1440#64 = r 4 - 1480#64 + BitVec.ofNat 64 40 by bv_decide] at sso ⊢
    refine (read_copied (fun i lt => ?_)).trans sso
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact copy4 (40 + i) (by omega)
  replace moved := moved.perm (as := ds ++ (es ++ failOwn r nbs rbs))
    (by
      dsimp only [moveRest]
      fail_perm)
  refine leads_applyDropCopy entry moved (by simp [failOwn, failRest]) q44 (by x_fact) forward4
    left fun q5' g5 out7 q54 saves5 forward5 last still5 => ?_
  have own (b : Word × Nat) (mem : b ∈ failOwn r nbs rbs) : b ∈ es ++ failOwn r nbs rbs :=
    List.mem_append_right _ mem
  replace message : StringAt (user p) H (r 4 - 1192#64) cn es out7 :=
    message.settled (still5.copies (applyText r) (own _ (by simp [failOwn, failRest])))
      fun d j pos nonzero mem => still5.blocks d j pos nonzero (List.mem_append_left _ mem)
  replace name : StringAt (user p) H (r 4 - 1256#64) ln nbs out7 :=
    name.settled (still5.copies (applyName r) (own _ (by simp [failOwn])))
      fun d j pos nonzero mem => still5.blocks d j pos nonzero (own _ (by simp [failOwn, mem]))
  replace text : StringAt (user p) H (r 4 - 1224#64) lr rbs out7 :=
    text.settled (still5.copies (applyReason r) (own _ (by simp [failOwn])))
      fun d j pos nonzero mem => still5.blocks d j pos nonzero (own _ (by simp [failOwn, mem]))
  replace spilled : readLE out7 (r 4 - 1424#64) 8 = r 4 - 1224#64 := by
    rw [show r 4 - 1424#64 = r 4 - 1480#64 + BitVec.ofNat 64 56 by bv_decide] at spilled ⊢
    have low := still5.copies (applyLow r) (own _ (by simp [failOwn, failRest]))
    refine (read_copied (fun i lt => ?_)).trans spilled
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact low (56 + i) (show 56 + i < 64 by omega)
  replace sso : readLE out7 (r 4 - 1440#64) 8 = r 4 - 1176#64 := by
    rw [show r 4 - 1440#64 = r 4 - 1480#64 + BitVec.ofNat 64 40 by bv_decide] at sso ⊢
    have low := still5.copies (applyLow r) (own _ (by simp [failOwn, failRest]))
    refine (read_copied (fun i lt => ?_)).trans sso
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact low (40 + i) (show 40 + i < 64 by omega)
  refine next _ _ out7 es ⟨q54, by x_fact, by x_fact, by x_fact, forward5⟩ (by x_fact)
    (by x_fact) (by x_fact) sso spilled message name text ?_
  rw [show n + 3 * c = n + c + c + c by omega]
  exact last

end BtcLean.Impl.ISA.X86.Chain
