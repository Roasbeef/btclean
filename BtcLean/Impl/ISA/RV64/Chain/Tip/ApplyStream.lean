import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyCheck
import BtcLean.Impl.ISA.RV64.Chain.Tip.FailParts

/-!
  # The message about an invalid block in Core's `ConnectTip` on RV64

  Checked claims:
  * `leads_applyStream`: the program writes the message into a stream and copies its string.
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
  {c k z n ln lr : Nat} {m0 m mid : Memory} {r u : Nat → Word} {i : Stage} {V W : ChainView}
  {R ts us nbs rbs : List (Word × Nat)} {f : TipPhase} {post : State → Prop}

/-- A stream survives a step that leaves its object alone. -/
private theorem stream_since {s : Word} {sbs S : List (Word × Nat)} {heap : Memory}
    (h : StreamAt p H lang s sbs mid) (step : Since H [] S 0 mid heap) (own : H.Owned mid s 376)
    (gap : ∀ q ∈ S, Apart q (s, 376)) : StreamAt p H lang s sbs heap := by
  have copy : Copy mid heap s s 376 :=
    (step.settled (D := [(s, 376)]) (by simp) (List.forall_mem_singleton.mpr own)
      (List.forall_mem_singleton.mpr gap)).copies _ (.head _)
  obtain ⟨⟨n, text⟩, voice, ⟨one, two, three⟩, apart⟩ := h
  have part : Part (s + 80#64, 32) (s, 376) :=
    .at_ (s := (s, 376)) 80#64 32 (Nat.le_of_ble_eq_true rfl)
  exact ⟨⟨n, text.since step (used_part own part) fun q mem => (gap q mem).mono_right part⟩,
    by rv_fact, ⟨by rv_fact, by rv_fact, by rv_fact⟩, apart⟩

set_option maxRecDepth 65536 in
/-- The program writes the message into a stream and copies its string. -/
theorem leads_applyStream
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i 1#64 code us f W (failOwn r nbs rbs) n mid)
    (later : Later p m0 mid) (regs : FailRegs r t cell u) (u9 : u 9 = r 2 - 1296#64)
    (u20 : u 20 = r 2 - 1264#64) (u22 : u 22 = 9679728#64)
    (name : StringAt p H (r 2 - 1296#64) ln nbs mid)
    (text : StringAt p H (r 2 - 1264#64) lr rbs mid) (notes : LogNotes r mid)
    (enough : n + 3 * c ≤ applyRoom c z)
    (next : ∀ q heap cn cs sbs, FailRegs r t cell q → q 8 = r 2 - 1216#64 →
      q 9 = r 2 - 1296#64 → q 20 = r 2 - 1264#64 → q 21 = r 2 - 1200#64 →
        StringAt p H (r 2 - 1200#64) cn cs heap → StreamAt p H lang (r 2 - 952#64) sbs heap →
          StringAt p H (r 2 - 1232#64) 0 [] heap → StringAt p H (r 2 - 1296#64) ln nbs heap →
            StringAt p H (r 2 - 1264#64) lr rbs heap → LogNotes r heap →
              ApplyState p lib H C K T cell r m V R ts i 1#64 code us f W
                (formOwn r cs sbs nbs rbs) (n + 3 * c) heap → Later p m0 heap →
                  Leads p lib ⟨coreRV64ConnectTipBase + 700#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 556#64, u, mid⟩ post := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨u2, u18, u25, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code' 576
  refine leads_pause (known := fun fin =>
    Changes [(r 2 - 1232#64, 32)] mid fin ∧ readLE fin (r 2 - 1232#64) 8 = r 2 - 1216#64 ∧
      readLE fin (r 2 - 1224#64) 8 = 0#64)
      ⟨by region, by rv_fact, by rv_fact⟩ fun fin ⟨step, first, size⟩ => ?_
  have own := state.1.owned (b := applyText r) (by simp)
  have noted : Since H [] [(r 2 - 1232#64, 32)] 0 mid fin :=
    .changes step (List.forall_mem_singleton.mpr own)
  replace name : StringAt p H (r 2 - 1296#64) ln nbs fin :=
    name.since noted (state.1.owned (b := applyName r) (by simp))
      (List.forall_mem_singleton.mpr (by region))
  replace text : StringAt p H (r 2 - 1264#64) lr rbs fin :=
    text.since noted (state.1.owned (b := applyReason r) (by simp))
      (List.forall_mem_singleton.mpr (by region))
  replace state := state.stored step (List.forall_mem_singleton.mpr
    ⟨(show Owned p.readable p.writable 8 (r 2 - 1232#64, 32) by region).write, applyText r,
      by simp, .refl⟩)
  have empty : StringAt p H (r 2 - 1232#64) 0 [] fin :=
    ⟨by rv_fact, r 2 - 1216#64, by rv_fact, .inl ⟨rfl, by omega, by bv_omega⟩⟩
  replace notes : LogNotes r fin := by
    have ⟨one, two, three, four⟩ := notes
    exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩
  clear step noted
  have later : Later p m0 fin := (state.base entry.ready.later).2
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyCall (X := [applyStream r])
    (rest := (applyName r :: nbs) ++ (applyReason r :: rbs) ++
      [applyHash r, applyLow r, applyWords r, applyText r, applyCopy r, applyList r,
        (r 2 - 1168#64, 144), (r 2 - 1048576#64, 2336)])
    entry (ret := coreRV64ConnectTipBase + 584#64) state (by fail_perm) (by rv_fact)
      (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
        entry.logs.streams ready (by region) (by rv_fact))
          (fun _ _ _ _ h => by
            obtain ⟨_, bs, form, stream⟩ := h
            exact form ▸ stream.apart)
            fun fa q E heap q2 saves out state still _ later => ?_
  obtain ⟨phase, sbs, rfl, stream⟩ := out
  rw [phase] at state
  replace name : StringAt p H (r 2 - 1296#64) ln nbs heap :=
    name.settled (still.copies (r 2 - 1296#64, 32) (by simp))
      fun a j pos nonzero mem => still.blocks a j pos nonzero (by simp [mem])
  replace text : StringAt p H (r 2 - 1264#64) lr rbs heap :=
    text.settled (still.copies (r 2 - 1264#64, 32) (by simp))
      fun a j pos nonzero mem => still.blocks a j pos nonzero (by simp [mem])
  replace empty : StringAt p H (r 2 - 1232#64) 0 [] heap :=
    empty.settled (still.copies (applyText r) (by simp))
      fun _ _ _ _ mem => absurd mem (List.not_mem_nil)
  replace notes : LogNotes r heap := by
    have ⟨one, two, three, four⟩ := notes
    have copy : Copy fin heap (r 2 - 1744#64) (r 2 - 1744#64) 416 :=
      still.copies (applyWords r) (by simp)
    exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩
  have code' := (entry.act.frozen later) .connectTip
  rv_run code' 676
  refine leads_pause (known := fun fin =>
    Changes [(r 2 - 1040#64, 16), applyList r] heap fin ∧
      LogValues (r 2 - 1024#64) (r 2 - 1296#64) (r 2 - 1264#64) fin)
      ⟨by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by rv_fact, by rv_fact⟩ fun fin ⟨step, values⟩ => ?_
  have outer := state.1.owned (b := (r 2 - 1168#64, 144)) (by simp)
  have inner := state.1.owned (b := applyList r) (by simp)
  have noted : Since H [] [(r 2 - 1040#64, 16), applyList r] 0 heap fin :=
    .changes step (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨used_part outer (show Part (r 2 - 1040#64, 16) (r 2 - 1168#64, 144) by region),
        inner⟩)
  have gap (q : Word × Nat) (one : Apart (r 2 - 1040#64, 16) q) (two : Apart (applyList r) q) :
      ∀ s ∈ [(r 2 - 1040#64, 16), applyList r], Apart s q := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨one, two⟩
  replace name : StringAt p H (r 2 - 1296#64) ln nbs fin :=
    name.since noted (state.1.owned (b := applyName r) (by simp))
      (gap _ (by region) (by region))
  replace text : StringAt p H (r 2 - 1264#64) lr rbs fin :=
    text.since noted (state.1.owned (b := applyReason r) (by simp))
      (gap _ (by region) (by region))
  replace empty : StringAt p H (r 2 - 1232#64) 0 [] fin :=
    empty.since noted (state.1.owned (b := applyText r) (by simp))
      (gap _ (by region) (by region))
  replace stream : StreamAt p H lang (r 2 - 952#64) sbs fin :=
    stream_since stream noted (state.1.owned (b := applyStream r) (by simp))
      (gap _ (by region) (by region))
  have words := (noted.settled (D := [applyWords r]) (by simp)
    (List.forall_mem_singleton.mpr (state.1.owned (b := applyWords r) (by simp)))
    (List.forall_mem_singleton.mpr (gap _ (by region) (by region)))).copies _ (.head _)
  replace notes : LogNotes r fin := by
    have ⟨one, two, three, four⟩ := notes
    exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩
  replace state := state.stored step (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨(show Owned p.readable p.writable 8 (r 2 - 1040#64, 16) by region).write,
      (r 2 - 1168#64, 144), by simp, by region⟩,
      (show Owned p.readable p.writable 8 (applyList r) by region).write, applyList r, by simp,
      .refl⟩)
  have later : Later p m0 fin := (state.base entry.ready.later).2
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyCall
    (X := applyList r ::
      (applyStream r :: sbs ++ (applyName r :: nbs ++ applyReason r :: rbs)))
    (rest := [applyHash r, applyLow r, applyWords r, applyText r, applyCopy r,
      (r 2 - 1168#64, 144), (r 2 - 1048576#64, 2336)])
    entry (ret := coreRV64ConnectTipBase + 684#64) state (by fail_perm) (by rv_fact)
      (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
        entry.logs.prints ready (by region) (by region) (by region) (by region) values stream
          name text (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
          (fun _ _ _ _ h => by
            obtain ⟨_, bs, form, _, _, _, apart⟩ := h
            exact apart)
            fun fb q E heap q2 saves out state still _ later => ?_
  obtain ⟨phase, sbs', rfl, stream, name, text, _⟩ := out
  rw [phase] at state
  clear step words
  replace empty : StringAt p H (r 2 - 1232#64) 0 [] heap :=
    empty.settled (still.copies (applyText r) (by simp))
      fun _ _ _ _ mem => absurd mem (List.not_mem_nil)
  replace notes : LogNotes r heap := by
    have ⟨one, two, three, four⟩ := notes
    have copy : Copy fin heap (r 2 - 1744#64) (r 2 - 1744#64) 416 :=
      still.copies (applyWords r) (by simp)
    exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyCall
    (X := (r 2 - 1200#64, 32) :: (applyStream r :: sbs'))
    (rest := [applyList r] ++ (applyName r :: nbs) ++ (applyReason r :: rbs) ++
      [applyHash r, applyLow r, applyWords r, applyText r, (r 2 - 1168#64, 144),
        (r 2 - 1048576#64, 2336)])
    entry (ret := coreRV64ConnectTipBase + 700#64) state (by fail_perm) (by rv_fact)
      (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
        entry.logs.copies ready (by region) (by region) stream (by rv_fact) (by rv_fact))
          (fun _ _ _ _ h => by
            obtain ⟨_, _, cs, form, _, _, apart⟩ := h
            exact apart)
            fun fc q E heap q2 saves out state still _ later => ?_
  obtain ⟨phase, cn, cs, rfl, copied, stream, _⟩ := out
  rw [phase] at state
  replace name : StringAt p H (r 2 - 1296#64) ln nbs heap :=
    name.settled (still.copies (r 2 - 1296#64, 32) (by simp))
      fun a j pos nonzero mem => still.blocks a j pos nonzero (by simp [mem])
  replace text : StringAt p H (r 2 - 1264#64) lr rbs heap :=
    text.settled (still.copies (r 2 - 1264#64, 32) (by simp))
      fun a j pos nonzero mem => still.blocks a j pos nonzero (by simp [mem])
  replace empty : StringAt p H (r 2 - 1232#64) 0 [] heap :=
    empty.settled (still.copies (applyText r) (by simp))
      fun _ _ _ _ mem => absurd mem (List.not_mem_nil)
  replace notes : LogNotes r heap := by
    have ⟨one, two, three, four⟩ := notes
    have copy := still.copies (applyWords r) (by simp)
    have copy : Copy _ heap (r 2 - 1744#64) (r 2 - 1744#64) 416 := copy
    exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩
  refine next q heap cn cs sbs' ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact)
    (by rv_fact) (by rv_fact) (by rv_fact) copied stream empty name text notes ?_ later
  rw [show n + 3 * c = n + c + c + c by omega]
  exact state.perm (by fail_perm)

end BtcLean.Impl.ISA.RV64.Chain
