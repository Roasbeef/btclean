import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyDrop

/-!
  # The line in the log about an invalid block in Core's `ConnectTip` on RV64

  Checked claims:
  * `leads_applyWrite`: the program writes the message to the log and returns the block of its
    string.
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
  {R ts us es nbs rbs rest : List (Word × Nat)} {f : TipPhase} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program returns the block of the message, if there is one. -/
private theorem leads_applyTextDrop
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i 1#64 code us f W (es ++ rest) n mid)
    (later : Later p m0 mid) (u2 : u 2 = r 2 - 1760#64) (u8 : u 8 = r 2 - 1216#64)
    (text : StringAt p H (r 2 - 1232#64) cn es mid)
    (next : ∀ q heap, q 2 = r 2 - 1760#64 → Keeps saved q u →
      ApplyState p lib H C K T cell r m V R ts i 1#64 code us f W rest n heap →
      RangesKept H rest mid heap → Later p m0 heap →
        Leads p lib ⟨coreRV64ConnectTipBase + 950#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 928#64, u, mid⟩ post := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have code' := (entry.act.frozen later) .connectTip
  obtain ⟨size, a, ptr, ⟨none, short, at_⟩ | ⟨cap, one, fit, small, room, nonzero, mine, live,
    off⟩⟩ := text
  · subst none
    have inside : a = r 2 - 1216#64 := by rw [at_]; bv_decide
    rv_run code' 950
    refine leads_branch (fun _ => ?_) fun no => absurd (inside.trans (by bv_decide)) no
    exact next _ mid (by rv_fact) (by rv_keeps) state (.refl ..) later
  · subst one
    have far : a ≠ r 2 - 1216#64 := fun same =>
      heap_outside off (same.trans (by bv_decide))
    have capacity : readLE mid (r 2 - 1216#64) 8 = BitVec.ofNat 64 cap := by
      rw [← room]
      congr 1
      bv_decide
    have block : H.block mid (readLE mid (r 2 - 1232#64) 8) (cap + 1) := ptr ▸ live
    have ⟨⟨host, _⟩, _⟩ := state.base entry.ready.later
    have keep := host.keep
    rv_run code' 950
    refine leads_branch (fun same => absurd (same.trans (by bv_decide)) far)
      fun _ => ?_
    rv_run code' 950
    unfold largeLimit at small
    rv_heap (leads_delete (n := cap + 1) (small := by omega)
      (size := by simp only [↓readPut]; rw [BitVec.ofNat_add]) entry.cover.heaps)
      with q heap same kept release
    obtain ⟨state, still⟩ := ApplyState.release (own := rest) state release (by omega) same
      (List.forall_mem_singleton.mpr (by region))
    exact next _ heap (by rv_fact) (by rv_keeps) state still (state.base entry.ready.later).2

set_option maxRecDepth 65536 in
/-- The program writes the message to the log and returns the block of its string. -/
theorem leads_applyWrite
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i 1#64 code us f W
      (es ++ failOwn r nbs rbs) n mid)
    (later : Later p m0 mid) (regs : FailRegs r t cell u) (u8 : u 8 = r 2 - 1216#64)
    (u9 : u 9 = r 2 - 1296#64) (u20 : u 20 = r 2 - 1264#64) (u10 : u 10 = T.logger)
    (message : StringAt p H (r 2 - 1232#64) cn es mid)
    (name : StringAt p H (r 2 - 1296#64) ln nbs mid)
    (text : StringAt p H (r 2 - 1264#64) lr rbs mid) (notes : LogNotes r mid)
    (enough : n + c ≤ applyRoom c z)
    (next : ∀ q heap, FailRegs r t cell q → q 9 = r 2 - 1296#64 → q 20 = r 2 - 1264#64 →
      StringAt p H (r 2 - 1296#64) ln nbs heap → StringAt p H (r 2 - 1264#64) lr rbs heap →
        ApplyState p lib H C K T cell r m V R ts i 1#64 code us f W
          (failOwn r nbs rbs) (n + c) heap → Later p m0 heap →
            Leads p lib ⟨coreRV64ConnectTipBase + 950#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 886#64, u, mid⟩ post := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨u2, u18, u25, kept⟩ := regs
  have ⟨one, two, three, four⟩ := notes
  have code' := (entry.act.frozen later) .connectTip
  rv_run code' 920
  refine leads_pause (known := fun fin =>
    Changes [(r 2 - 1760#64, 16), (r 2 - 1344#64, 16)] mid fin ∧
      readLE fin (r 2 - 1760#64) 8 = 18446744073709551615#64 ∧
        readLE fin (r 2 - 1752#64) 8 = 4#64)
      ⟨by region, by rv_fact, by rv_fact⟩ fun fin ⟨step, level, category⟩ => ?_
  have low := state.1.owned (b := applyLow r) (by simp)
  have words : H.Owned mid (r 2 - 1744#64) 416 := state.1.owned (b := applyWords r) (by simp)
  have noted : Since H [] [(r 2 - 1760#64, 16), (r 2 - 1344#64, 16)] 0 mid fin := by
    refine .changes step ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨low, used_part words (show Part (r 2 - 1344#64, 16) (r 2 - 1744#64, 416) by region)⟩
  have apart (a : Word × Nat) (one : Apart (r 2 - 1760#64, 16) a)
      (two : Apart (r 2 - 1344#64, 16) a) :
      ∀ q ∈ [(r 2 - 1760#64, 16), (r 2 - 1344#64, 16)], Apart q a := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨one, two⟩
  have length : readLE fin (r 2 - 1224#64) 8 = readLE mid (r 2 - 1224#64) 8 := by rv_fact
  have pointer : readLE fin (r 2 - 1232#64) 8 = readLE mid (r 2 - 1232#64) 8 := by rv_fact
  replace message : StringAt p H (r 2 - 1232#64) cn es fin :=
    message.since noted (state.1.owned (b := applyText r) (by simp))
      (apart _ (by region) (by region))
  replace name : StringAt p H (r 2 - 1296#64) ln nbs fin :=
    name.since noted (state.1.owned (b := applyName r) (by simp))
      (apart _ (by region) (by region))
  replace text : StringAt p H (r 2 - 1264#64) lr rbs fin :=
    text.since noted (state.1.owned (b := applyReason r) (by simp))
      (apart _ (by region) (by region))
  replace state := state.stored step (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨(show Owned p.readable p.writable 8 (r 2 - 1760#64, 16) by region).write,
      applyLow r, by simp, .refl⟩,
      (show Owned p.readable p.writable 8 (r 2 - 1344#64, 16) by region).write, applyWords r,
      by simp, show Part (r 2 - 1344#64, 16) (r 2 - 1744#64, 416) by region⟩)
  clear step noted notes
  have later : Later p m0 fin := (state.base entry.ready.later).2
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyCall (X := (u 2, 16) :: (r 2 - 1232#64, 32) :: es)
    (rest := (applyName r :: nbs) ++ (applyReason r :: rbs) ++
      [applyHash r, applyWords r, applyCopy r, applyList r, applyStream r, (r 2 - 1168#64, 144),
        (r 2 - 1048576#64, 2336)])
    entry (ret := coreRV64ConnectTipBase + 928#64) state (by rw [u2]; fail_perm)
      (by rv_fact) (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
        entry.logs.writes (a := r 2 - 1232#64) ready (by simp only [↓readPut]; region) (by region)
          message (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
          (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
          (fun _ _ _ _ h => by
            obtain ⟨_, _, _, apart⟩ := h
            exact apart)
            fun fa q E heap q2 saves out state still _ later => ?_
  obtain ⟨phase, same, message, _⟩ := out
  rw [phase, same] at state
  replace name : StringAt p H (r 2 - 1296#64) ln nbs heap :=
    name.settled (still.copies (r 2 - 1296#64, 32) (by simp))
      fun a j pos nonzero mem => still.blocks a j pos nonzero (by simp [mem])
  replace text : StringAt p H (r 2 - 1264#64) lr rbs heap :=
    text.settled (still.copies (r 2 - 1264#64, 32) (by simp))
      fun a j pos nonzero mem => still.blocks a j pos nonzero (by simp [mem])
  clear still
  replace state := state.perm (as := es ++ failOwn r nbs rbs) (by
    simp only [↓readPut]
    fail_perm)
  have q8 : q 8 = r 2 - 1216#64 := by rv_fact
  have q9 : q 9 = r 2 - 1296#64 := by rv_fact
  have q20 : q 20 = r 2 - 1264#64 := by rv_fact
  have regs : FailRegs r t cell q := ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
  refine leads_applyTextDrop (es := es) (rest := failOwn r nbs rbs) entry state later q2 q8
    message fun q' heap' q2' saves' state still later => ?_
  replace name : StringAt p H (r 2 - 1296#64) ln nbs heap' :=
    name.settled (still.copies (r 2 - 1296#64, 32) (by simp [failOwn]))
      fun a j pos nonzero mem => still.blocks a j pos nonzero (by simp [failOwn, mem])
  replace text : StringAt p H (r 2 - 1264#64) lr rbs heap' :=
    text.settled (still.copies (r 2 - 1264#64, 32) (by simp [failOwn]))
      fun a j pos nonzero mem => still.blocks a j pos nonzero (by simp [failOwn, mem])
  exact next q' heap' ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact)
    (by rv_fact) name text state later

end BtcLean.Impl.ISA.RV64.Chain
