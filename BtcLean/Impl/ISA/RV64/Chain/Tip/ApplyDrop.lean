import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyLend
import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyStream

/-!
  # The end of the stream about an invalid block in Core's `ConnectTip` on RV64

  Checked claims:
  * `leads_applyDrop`: the program destroys the stream and moves the message into the string that it
    writes to the log.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e t code : Word}
  {c k z n ln lr cn : Nat} {m0 m mid : Memory} {r u : Nat → Word} {i : Stage} {V W : ChainView}
  {R ts us cs sbs nbs rbs rest : List (Word × Nat)} {f : TipPhase} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program returns the block of the text in the stream, if there is one. -/
private theorem leads_applyDropText
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i 1#64 code us f W
      (formOwn r cs sbs nbs rbs) n mid)
    (later : Later p m0 mid) (u2 : u 2 = r 2 - 1760#64)
    (u10 : u 10 = readLE mid (r 2 - 872#64) 8) (u15 : u 15 = r 2 - 856#64)
    (text : StringAt p H (r 2 - 872#64) ln sbs mid)
    (next : ∀ q heap, q 2 = r 2 - 1760#64 → Keeps saved q u →
      ApplyState p lib H C K T cell r m V R ts i 1#64 code us f W
        (formOwn r cs [] nbs rbs) n heap →
      RangesKept H (formOwn r cs [] nbs rbs) mid heap → Later p m0 heap →
        Leads p lib ⟨coreRV64ConnectTipBase + 762#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 744#64, u, mid⟩ post := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have code' := (entry.act.frozen later) .connectTip
  obtain ⟨size, a, ptr, ⟨none, short, at_⟩ | ⟨cap, one, fit, small, room, nonzero, mine, live,
    off⟩⟩ := text
  · subst none
    have inside : a = r 2 - 856#64 := by rw [at_]; bv_decide
    rv_run code' 762
    refine leads_branch (fun _ => ?_) fun no => absurd (inside.trans (by bv_decide)) no
    exact next _ mid (by rv_fact) (by rv_keeps) state (.refl ..) later
  · subst one
    have far : a ≠ r 2 - 856#64 := fun same =>
      heap_outside off (same.trans (by bv_decide))
    have capacity : readLE mid (r 2 - 856#64) 8 = BitVec.ofNat 64 cap := by
      rw [← room]
      congr 1
      bv_decide
    have block : H.block mid (readLE mid (r 2 - 872#64) 8) (cap + 1) := ptr ▸ live
    have ⟨⟨host, _⟩, _⟩ := state.base entry.ready.later
    have keep := host.keep
    rv_run code' 762
    refine leads_branch (fun same => absurd (same.trans (by bv_decide)) far)
      fun _ => ?_
    rv_run code' 762
    replace state := state.perm (as := (a, cap + 1) :: formOwn r cs [] nbs rbs) (by fail_perm)
    unfold largeLimit at small
    rv_heap (leads_delete (n := cap + 1) (small := by omega)
      (size := by simp only [↓readPut]; rw [BitVec.ofNat_add]) entry.cover.heaps)
      with q heap same kept release
    rw [ptr] at release
    obtain ⟨state, still⟩ := ApplyState.release state release (by omega) same
      (List.forall_mem_singleton.mpr (by region))
    exact next _ heap (by rv_fact) (by rv_keeps) state still (state.base entry.ready.later).2

set_option maxRecDepth 65536 in
/-- The program returns the block of the copy of the message, if there is one. -/
private theorem leads_applyDropCopy
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i 1#64 code us f W (cs ++ rest) n mid)
    (later : Later p m0 mid) (u2 : u 2 = r 2 - 1760#64)
    (text : StringAt p H (r 2 - 1200#64) cn cs mid)
    (next : ∀ q heap, q 2 = r 2 - 1760#64 → Keeps saved q u →
      ApplyState p lib H C K T cell r m V R ts i 1#64 code us f W rest n heap →
      RangesKept H rest mid heap → Later p m0 heap →
        Leads p lib ⟨coreRV64ConnectTipBase + 878#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 854#64, u, mid⟩ post := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have code' := (entry.act.frozen later) .connectTip
  obtain ⟨size, a, ptr, ⟨none, short, at_⟩ | ⟨cap, one, fit, small, room, nonzero, mine, live,
    off⟩⟩ := text
  · subst none
    have inside : a = r 2 - 1184#64 := by rw [at_]; bv_decide
    rv_run code' 878
    refine leads_branch (fun _ => ?_) fun no => absurd (inside.trans (by bv_decide)) no
    exact next _ mid (by rv_fact) (by rv_keeps) state (.refl ..) later
  · subst one
    have far : a ≠ r 2 - 1184#64 := fun same =>
      heap_outside off (same.trans (by bv_decide))
    have capacity : readLE mid (r 2 - 1184#64) 8 = BitVec.ofNat 64 cap := by
      rw [← room]
      congr 1
      bv_decide
    have block : H.block mid (readLE mid (r 2 - 1200#64) 8) (cap + 1) := ptr ▸ live
    have ⟨⟨host, _⟩, _⟩ := state.base entry.ready.later
    have keep := host.keep
    rv_run code' 878
    refine leads_branch (fun same => absurd (same.trans (by bv_decide)) far)
      fun _ => ?_
    rv_run code' 878
    unfold largeLimit at small
    rv_heap (leads_delete (n := cap + 1) (small := by omega)
      (size := by simp only [↓readPut]; rw [BitVec.ofNat_add]) entry.cover.heaps)
      with q heap same kept release
    obtain ⟨state, still⟩ := ApplyState.release (own := rest) state release (by omega) same
      (List.forall_mem_singleton.mpr (by region))
    exact next _ heap (by rv_fact) (by rv_keeps) state still (state.base entry.ready.later).2

/-- The parts of the frame after the text of the stream, without the stream. -/
private abbrev dropRest (r : Nat → Word) (cs nbs rbs : List (Word × Nat)) : List (Word × Nat) :=
  (applyCopy r :: cs) ++ [applyList r] ++ (applyName r :: nbs) ++ (applyReason r :: rbs) ++
    [applyHash r, applyLow r, applyWords r, applyText r, (r 2 - 1168#64, 144),
      (r 2 - 1048576#64, 2336)]

/-- Strings survive a call that does not get their ranges. -/
private theorem strings_settled {l : List (Word × Nat × List (Word × Nat))} {heap : Memory}
    (h : ∀ s ∈ l, StringAt p H s.1 s.2.1 s.2.2 mid) (still : RangesKept H rest mid heap)
    (inside : ∀ s ∈ l, (s.1, 32) ∈ rest ∧ ∀ b ∈ s.2.2, b ∈ rest) :
    ∀ s ∈ l, StringAt p H s.1 s.2.1 s.2.2 heap := fun s mem =>
  (h s mem).settled (still.copies (s.1, 32) (inside s mem).1) fun a j pos nonzero part =>
    still.blocks a j pos nonzero ((inside s mem).2 _ part)

/-- Strings survive stores that leave their objects alone. -/
private theorem strings_since {l : List (Word × Nat × List (Word × Nat))} {heap : Memory}
    {S : List (Word × Nat)} (h : ∀ s ∈ l, StringAt p H s.1 s.2.1 s.2.2 mid)
    (step : Since H [] S 0 mid heap) (own : ∀ s ∈ l, H.Owned mid s.1 32)
    (gap : ∀ s ∈ l, ∀ q ∈ S, Apart q (s.1, 32)) :
    ∀ s ∈ l, StringAt p H s.1 s.2.1 s.2.2 heap := fun s mem =>
  (h s mem).since step (own s mem) (gap s mem)

/-- The words for the log survive a step that keeps their range. -/
private theorem notes_copy {heap : Memory} (notes : LogNotes r mid)
    (copy : Copy mid heap (r 2 - 1744#64) (r 2 - 1744#64) 416) : LogNotes r heap := by
  have ⟨one, two, three, four⟩ := notes
  exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩

set_option maxRecDepth 65536 in
/-- The program destroys the stream and moves the message into the string that it writes to the
log. -/
theorem leads_applyDrop
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i 1#64 code us f W
      (formOwn r cs sbs nbs rbs) n mid)
    (later : Later p m0 mid) (regs : FailRegs r t cell u) (u8 : u 8 = r 2 - 1216#64)
    (u9 : u 9 = r 2 - 1296#64) (u20 : u 20 = r 2 - 1264#64) (u21 : u 21 = r 2 - 1200#64)
    (copied : StringAt p H (r 2 - 1200#64) cn cs mid)
    (stream : StreamAt p H lang (r 2 - 952#64) sbs mid)
    (empty : StringAt p H (r 2 - 1232#64) 0 [] mid)
    (name : StringAt p H (r 2 - 1296#64) ln nbs mid)
    (text : StringAt p H (r 2 - 1264#64) lr rbs mid) (notes : LogNotes r mid)
    (enough : n + 4 * c ≤ applyRoom c z)
    (next : ∀ q heap es, FailRegs r t cell q → q 8 = r 2 - 1216#64 → q 9 = r 2 - 1296#64 →
      q 20 = r 2 - 1264#64 → q 10 = T.logger → StringAt p H (r 2 - 1232#64) cn es heap →
        StringAt p H (r 2 - 1296#64) ln nbs heap → StringAt p H (r 2 - 1264#64) lr rbs heap →
          LogNotes r heap → ApplyState p lib H C K T cell r m V R ts i 1#64 code us f W
            (es ++ failOwn r nbs rbs) (n + 4 * c) heap → Later p m0 heap →
              Leads p lib ⟨coreRV64ConnectTipBase + 886#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 700#64, u, mid⟩ post := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨u2, u18, u25, kept⟩ := regs
  have words := entry.words
  have fixed {a value : Word} (h : Given p 8 (a, 8) ∧ readLE m0 a 8 = value) {heap : Memory}
      (later : Later p m0 heap) : readLE heap a 8 = value :=
    (h.1.first later 8 (Nat.le_refl 8)).trans h.2
  have streamShown := words.stream.1.shown
  have bufferShown := words.buffer.1.shown
  have streamValue := fixed words.stream later
  have bufferValue := fixed words.buffer later
  obtain ⟨⟨ls, string⟩, voice, ⟨one, two, three⟩, apart⟩ := stream
  have code' := (entry.act.frozen later) .connectTip
  rv_run code' 744
  refine leads_pause (known := fun fin =>
    Changes [(r 2 - 952#64, 16), (r 2 - 840#64, 8)] mid fin ∧
      readLE fin (r 2 - 872#64) 8 = readLE mid (r 2 - 872#64) 8)
    ⟨by region, by rv_fact⟩ fun fin ⟨step, pointer⟩ => ?_
  have object : H.Owned mid (r 2 - 952#64) 376 := state.1.owned (b := applyStream r) (by simp)
  have noted : Since H [] [(r 2 - 952#64, 16), (r 2 - 840#64, 8)] 0 mid fin := by
    refine .changes step ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨used_part object (show Part (r 2 - 952#64, 16) (r 2 - 952#64, 376) by region),
      used_part object (show Part (r 2 - 840#64, 8) (r 2 - 952#64, 376) by region)⟩
  have inner : Part (r 2 - 872#64, 32) (r 2 - 952#64, 376) := by region
  replace string : StringAt p H (r 2 - 872#64) ls sbs fin := by
    rw [show r 2 - 952#64 + 80#64 = r 2 - 872#64 by bv_decide] at string
    refine string.since noted (used_part object inner) ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, by region⟩
  have texts : ∀ s ∈ [(r 2 - 1200#64, cn, cs), (r 2 - 1232#64, 0, []),
      (r 2 - 1296#64, ln, nbs), (r 2 - 1264#64, lr, rbs)], StringAt p H s.1 s.2.1 s.2.2 fin := by
    refine strings_since ?_ noted ?_ ?_
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨copied, empty, name, text⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨state.1.owned (b := applyCopy r) (by simp),
        state.1.owned (b := applyText r) (by simp), state.1.owned (b := applyName r) (by simp),
        state.1.owned (b := applyReason r) (by simp)⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨by region, by region⟩, ⟨by region, by region⟩, ⟨by region, by region⟩,
        by region, by region⟩
  replace notes : LogNotes r fin := by
    refine notes_copy notes ?_
    exact (noted.settled (D := [applyWords r]) (by simp)
      (List.forall_mem_singleton.mpr (state.1.owned (b := applyWords r) (by simp))) (by
        simp only [List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true]
        exact ⟨by region, by region⟩)).copies _ (.head _)
  replace state := state.stored step (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨(show Owned p.readable p.writable 8 (r 2 - 952#64, 16) by region).write,
      applyStream r, by simp, show Part (r 2 - 952#64, 16) (r 2 - 952#64, 376) by region⟩,
      (show Owned p.readable p.writable 8 (r 2 - 840#64, 8) by region).write, applyStream r,
      by simp, show Part (r 2 - 840#64, 8) (r 2 - 952#64, 376) by region⟩)
  have voice' : readLE fin (r 2 - 888#64) 8 = lang := by rv_fact
  have one' : readLE fin (r 2 - 800#64) 8 = 0#64 := by rv_fact
  have two' : readLE fin (r 2 - 640#64) 8 = r 2 - 776#64 := by rv_fact
  have three' : readLE fin (r 2 - 632#64) 8 = lang := by rv_fact
  clear step noted copied empty name text
  have later : Later p m0 fin := (state.base entry.ready.later).2
  have code' := (entry.act.frozen later) .connectTip
  change Leads p lib ⟨coreRV64ConnectTipBase + 744#64, _, fin⟩ post
  refine leads_applyDropText (cs := cs) (nbs := nbs) (rbs := rbs) entry state later (by rv_fact)
    (by rv_fact) (by rv_fact) string fun q heap q2 saves state still later => ?_
  have q8 : q 8 = r 2 - 1216#64 := by rv_fact
  have q9 : q 9 = r 2 - 1296#64 := by rv_fact
  have q20 : q 20 = r 2 - 1264#64 := by rv_fact
  have q21 : q 21 = r 2 - 1200#64 := by rv_fact
  have regs : FailRegs r t cell q := ⟨q2, by rv_fact, by rv_fact, by rv_keeps⟩
  replace texts : ∀ s ∈ [(r 2 - 1200#64, cn, cs), (r 2 - 1232#64, 0, []),
      (r 2 - 1296#64, ln, nbs), (r 2 - 1264#64, lr, rbs)], StringAt p H s.1 s.2.1 s.2.2 heap :=
    strings_settled texts still (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      simp +contextual [formOwn])
  replace notes : LogNotes r heap := notes_copy notes (still.copies (applyWords r) (by simp))
  have whole : Copy fin heap (r 2 - 952#64) (r 2 - 952#64) 376 :=
    still.copies (applyStream r) (by simp)
  replace voice' : readLE heap (r 2 - 888#64) 8 = lang := by rv_fact
  replace one' : readLE heap (r 2 - 800#64) 8 = 0#64 := by rv_fact
  replace two' : readLE heap (r 2 - 640#64) 8 = r 2 - 776#64 := by rv_fact
  replace three' : readLE heap (r 2 - 632#64) 8 = lang := by rv_fact
  clear whole still
  have ⟨u2, u18, u25, kept⟩ := regs
  have plainShown := words.plain.1.shown
  have plainValue := fixed words.plain later
  have code' := (entry.act.frozen later) .connectTip
  rv_run code' 778
  refine leads_pause (known := fun fin => Changes [(r 2 - 944#64, 8)] heap fin)
    (by region) fun fin step => ?_
  have object : H.Owned heap (r 2 - 952#64) 376 := state.1.owned (b := applyStream r) (by simp)
  have noted : Since H [] [(r 2 - 944#64, 8)] 0 heap fin :=
    .changes step (List.forall_mem_singleton.mpr
      (used_part object (show Part (r 2 - 944#64, 8) (r 2 - 952#64, 376) by region)))
  have inner : ∀ s ∈ [(r 2 - 1200#64, cn, cs), (r 2 - 1232#64, 0, []),
      (r 2 - 1296#64, ln, nbs), (r 2 - 1264#64, lr, rbs)],
      ∀ q ∈ [(r 2 - 944#64, 8)], Apart q (s.1, 32) := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, by region, by region, by region⟩
  replace texts : ∀ s ∈ [(r 2 - 1200#64, cn, cs), (r 2 - 1232#64, 0, []),
      (r 2 - 1296#64, ln, nbs), (r 2 - 1264#64, lr, rbs)], StringAt p H s.1 s.2.1 s.2.2 fin :=
    strings_since texts noted (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨state.1.owned (b := applyCopy r) (by simp),
        state.1.owned (b := applyText r) (by simp), state.1.owned (b := applyName r) (by simp),
        state.1.owned (b := applyReason r) (by simp)⟩) inner
  replace notes : LogNotes r fin := by
    refine notes_copy notes ?_
    exact (noted.settled (D := [applyWords r]) (by simp)
      (List.forall_mem_singleton.mpr (state.1.owned (b := applyWords r) (by simp))) (by
        simp only [List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true]
        region)).copies _ (.head _)
  replace state := state.stored step (List.forall_mem_singleton.mpr
    ⟨(show Owned p.readable p.writable 8 (r 2 - 944#64, 8) by region).write, applyStream r,
      by simp, show Part (r 2 - 944#64, 8) (r 2 - 952#64, 376) by region⟩)
  replace voice' : readLE fin (r 2 - 888#64) 8 = lang := by rv_fact
  replace one' : readLE fin (r 2 - 800#64) 8 = 0#64 := by rv_fact
  replace two' : readLE fin (r 2 - 640#64) 8 = r 2 - 776#64 := by rv_fact
  replace three' : readLE fin (r 2 - 632#64) 8 = lang := by rv_fact
  clear step noted inner
  have later : Later p m0 fin := (state.base entry.ready.later).2
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyCall (X := [applyStream r]) (rest := dropRest r cs nbs rbs)
    entry (ret := coreRV64ConnectTipBase + 786#64) state (by unfold dropRest; fail_perm)
      (by rv_fact) (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
        entry.logs.drops (a := r 2 - 888#64) ready (by region) (by region) voice' (by rv_fact))
          (fun _ _ _ _ h => by
            obtain ⟨_, same, _⟩ := h
            exact same ▸ List.pairwise_singleton _ _)
            fun fa q E heap q2 saves out state still _ later => ?_
  obtain ⟨phase, same, whole⟩ := out
  rw [phase, same] at state
  replace texts : ∀ s ∈ [(r 2 - 1200#64, cn, cs), (r 2 - 1232#64, 0, []),
      (r 2 - 1296#64, ln, nbs), (r 2 - 1264#64, lr, rbs)], StringAt p H s.1 s.2.1 s.2.2 heap :=
    strings_settled texts still (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      simp +contextual [dropRest])
  replace notes : LogNotes r heap :=
    notes_copy notes (still.copies (applyWords r) (by simp [dropRest]))
  replace one' : readLE heap (r 2 - 800#64) 8 = 0#64 := by rv_fact
  replace two' : readLE heap (r 2 - 640#64) 8 = r 2 - 776#64 := by rv_fact
  replace three' : readLE heap (r 2 - 632#64) 8 = lang := by rv_fact
  clear whole still voice'
  have q8 : q 8 = r 2 - 1216#64 := by rv_fact
  have q9 : q 9 = r 2 - 1296#64 := by rv_fact
  have q20 : q 20 = r 2 - 1264#64 := by rv_fact
  have q21 : q 21 = r 2 - 1200#64 := by rv_fact
  have regs : FailRegs r t cell q := ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
  have ⟨u2, u18, u25, kept⟩ := regs
  have listShown := words.list.1.shown
  have secondShown := words.second.1.shown
  have thirdShown := words.third.1.shown
  have shiftShown := words.shift.1.shown
  have baseShown := words.base.1.shown
  have listValue := fixed words.list later
  have secondValue := fixed words.second later
  have thirdValue := fixed words.third later
  have shiftValue := fixed words.shift later
  have baseValue := fixed words.base later
  have code' := (entry.act.frozen later) .connectTip
  rv_run code' 816
  rw [show 1744#64 + (r 2 + 18446744073709549872#64) = r 2 by bv_decide]
  rv_run code' 838
  refine leads_pause (known := fun fin => Changes [(r 2 - 952#64, 8), (r 2 - 840#64, 8)] heap fin)
    (by region) fun fin step => ?_
  have object : H.Owned heap (r 2 - 952#64) 376 := state.1.owned (b := applyStream r) (by simp)
  have noted : Since H [] [(r 2 - 952#64, 8), (r 2 - 840#64, 8)] 0 heap fin := by
    refine .changes step ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨used_part object (show Part (r 2 - 952#64, 8) (r 2 - 952#64, 376) by region),
      used_part object (show Part (r 2 - 840#64, 8) (r 2 - 952#64, 376) by region)⟩
  have inner : ∀ s ∈ [(r 2 - 1200#64, cn, cs), (r 2 - 1232#64, 0, []),
      (r 2 - 1296#64, ln, nbs), (r 2 - 1264#64, lr, rbs)],
      ∀ q ∈ [(r 2 - 952#64, 8), (r 2 - 840#64, 8)], Apart q (s.1, 32) := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨by region, by region⟩, ⟨by region, by region⟩, ⟨by region, by region⟩,
      by region, by region⟩
  replace texts : ∀ s ∈ [(r 2 - 1200#64, cn, cs), (r 2 - 1232#64, 0, []),
      (r 2 - 1296#64, ln, nbs), (r 2 - 1264#64, lr, rbs)], StringAt p H s.1 s.2.1 s.2.2 fin :=
    strings_since texts noted (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨state.1.owned (b := applyCopy r) (by simp [dropRest]),
        state.1.owned (b := applyText r) (by simp [dropRest]),
        state.1.owned (b := applyName r) (by simp [dropRest]),
        state.1.owned (b := applyReason r) (by simp [dropRest])⟩) inner
  replace notes : LogNotes r fin := by
    refine notes_copy notes ?_
    exact (noted.settled (D := [applyWords r]) (by simp)
      (List.forall_mem_singleton.mpr (state.1.owned (b := applyWords r) (by simp [dropRest]))) (by
        simp only [List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true]
        exact ⟨by region, by region⟩)).copies _ (.head _)
  replace state := state.stored step (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨(show Owned p.readable p.writable 8 (r 2 - 952#64, 8) by region).write,
      applyStream r, by simp, show Part (r 2 - 952#64, 8) (r 2 - 952#64, 376) by region⟩,
      (show Owned p.readable p.writable 8 (r 2 - 840#64, 8) by region).write, applyStream r,
      by simp, show Part (r 2 - 840#64, 8) (r 2 - 952#64, 376) by region⟩)
  have ios : IosAt lang (r 2 - 840#64) fin := by
    refine ⟨?_, ?_, ?_⟩
    · rw [show r 2 - 840#64 + 40#64 = r 2 - 800#64 by bv_decide]
      rv_fact
    · rw [show r 2 - 840#64 + 200#64 = r 2 - 640#64 by bv_decide,
        show r 2 - 840#64 + 64#64 = r 2 - 776#64 by bv_decide]
      rv_fact
    · rw [show r 2 - 840#64 + 208#64 = r 2 - 632#64 by bv_decide]
      rv_fact
  clear step noted inner one' two' three'
  have later : Later p m0 fin := (state.base entry.ready.later).2
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyCall (X := [applyStream r]) (rest := dropRest r cs nbs rbs)
    entry (ret := coreRV64ConnectTipBase + 846#64) state (.refl _)
      (by rv_fact) (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
        entry.logs.ends (a := r 2 - 840#64) ready (by region) (by region) ios (by rv_fact))
          (fun _ _ _ _ h => by
            obtain ⟨_, same, _⟩ := h
            exact same ▸ List.pairwise_singleton _ _)
            fun fb q E heap q2 saves out state still _ later => ?_
  obtain ⟨phase, same, _⟩ := out
  rw [phase, same] at state
  replace texts : ∀ s ∈ [(r 2 - 1200#64, cn, cs), (r 2 - 1232#64, 0, []),
      (r 2 - 1296#64, ln, nbs), (r 2 - 1264#64, lr, rbs)], StringAt p H s.1 s.2.1 s.2.2 heap :=
    strings_settled texts still (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      simp +contextual [dropRest])
  replace notes : LogNotes r heap :=
    notes_copy notes (still.copies (applyWords r) (by simp [dropRest]))
  clear still ios
  have q8 : q 8 = r 2 - 1216#64 := by rv_fact
  have q9 : q 9 = r 2 - 1296#64 := by rv_fact
  have q20 : q 20 = r 2 - 1264#64 := by rv_fact
  have q21 : q 21 = r 2 - 1200#64 := by rv_fact
  have q22 : q 22 = r 2 - 1232#64 := by rv_fact
  have regs : FailRegs r t cell q := ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
  have ⟨u2, u18, u25, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyCall (X := applyText r :: applyCopy r :: cs)
    (rest := [applyStream r, applyList r] ++ (applyName r :: nbs) ++ (applyReason r :: rbs) ++
      [applyHash r, applyLow r, applyWords r, (r 2 - 1168#64, 144), (r 2 - 1048576#64, 2336)])
    entry (ret := coreRV64ConnectTipBase + 854#64) state (by unfold dropRest; fail_perm)
      (by rv_fact) (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
        entry.logs.moves ready (by region) (by region)
          (texts (r 2 - 1232#64, 0, []) (by simp)) (texts (r 2 - 1200#64, cn, cs) (by simp))
          (by rv_fact) (by rv_fact))
          (fun _ _ _ _ h => by
            obtain ⟨_, _, _, _, _, _, _, apart⟩ := h
            exact apart)
            fun fd q E heap q2 saves out state still _ later => ?_
  obtain ⟨phase, k', es, ds, same, moved, left, _⟩ := out
  rw [phase, same] at state
  have both : ∀ s ∈ [(r 2 - 1296#64, ln, nbs), (r 2 - 1264#64, lr, rbs)],
      StringAt p H s.1 s.2.1 s.2.2 heap := by
    refine strings_settled (fun s mem => texts s
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))) still (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      simp +contextual)
  replace notes : LogNotes r heap :=
    notes_copy notes (still.copies (applyWords r) (by simp))
  clear still texts
  have q8 : q 8 = r 2 - 1216#64 := by rv_fact
  have q9 : q 9 = r 2 - 1296#64 := by rv_fact
  have q20 : q 20 = r 2 - 1264#64 := by rv_fact
  have regs : FailRegs r t cell q := ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
  have ⟨u2, u18, u25, kept⟩ := regs
  replace state := state.perm (as := ds ++ (es ++ failOwn r nbs rbs)) (by fail_perm)
  refine leads_applyDropCopy (cs := ds) (rest := es ++ failOwn r nbs rbs) (cn := k') entry state
    later u2 left fun q' heap' q2' saves' state still later => ?_
  have all : ∀ s ∈ [(r 2 - 1232#64, cn, es), (r 2 - 1296#64, ln, nbs), (r 2 - 1264#64, lr, rbs)],
      StringAt p H s.1 s.2.1 s.2.2 heap' := by
    refine strings_settled (fun s mem => ?_) still (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      simp +contextual [failOwn])
    rcases List.mem_cons.mp mem with rfl | mem
    · exact moved
    · exact both s mem
  replace notes : LogNotes r heap' :=
    notes_copy notes (still.copies (applyWords r) (by simp [failOwn]))
  clear still both moved left
  have p8 : q' 8 = r 2 - 1216#64 := by rv_fact
  have p9 : q' 9 = r 2 - 1296#64 := by rv_fact
  have p20 : q' 20 = r 2 - 1264#64 := by rv_fact
  have regs' : FailRegs r t cell q' := ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 886#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready => entry.calls.log ready)
      fun q heap q2 saves q10 state still _ later => ?_
  have last : ∀ s ∈ [(r 2 - 1232#64, cn, es), (r 2 - 1296#64, ln, nbs), (r 2 - 1264#64, lr, rbs)],
      StringAt p H s.1 s.2.1 s.2.2 heap :=
    strings_settled all still (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      simp +contextual [failOwn])
  replace notes : LogNotes r heap :=
    notes_copy notes (still.copies (applyWords r) (by simp [failOwn]))
  refine next q heap es ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact)
    (by rv_fact) (by rv_fact) q10 (last (r 2 - 1232#64, cn, es) (by simp))
    (last (r 2 - 1296#64, ln, nbs) (by simp)) (last (r 2 - 1264#64, lr, rbs) (by simp)) notes
    ?_ later
  rw [show n + 4 * c = n + c + c + c + c by omega]
  exact state

end BtcLean.Impl.ISA.RV64.Chain
