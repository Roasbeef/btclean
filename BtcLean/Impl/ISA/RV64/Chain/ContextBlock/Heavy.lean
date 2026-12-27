import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Halted
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Heavy.HeavyPrinted
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Heavy.HeavyWritten
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Reject
import BtcLean.Impl.ISA.RV64.Chain.StreamTexts

/-!
  # The rejection of a heavy block in ContextualCheckBlock of Core on RV64

  The program builds the reason, prints the message into a string stream, copies its text into
  a string and destroys the stream. Then it records both strings in the state and returns them.

  Checked claims:
  * `Closing.heavy`: a block over the weight limit gets the code `BLOCK_CONSENSUS`, and the
    program comes to the common end with the result false.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {M : StreamModel p}
  {m heap : Memory} {r u : Nat → Word} {cell a : Word} {b : BtcLean.Block} {P : ChainParams}
  {rest : Branch} {c : Nat} {post : State → Prop}

/-- The places of the two strings. -/
theorem heavyPlaces (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (taken : H.Owned m (r 2 - 17488#64) 17488) (gap : Apart (r 2 - 17488#64, 17488) (r 11, 72))
    (fresh : FreshState p H (r 11) m) :
    Desk p H (lower r) (r 2 - 800#64) (r 11) (r 2 - 664#64) (r 2 - 696#64) m := by
  obtain ⟨state, stateTaken, _, _, _⟩ := fresh
  have low : r 2 - 800#64 - 4272#64 = r 2 - 5072#64 := by
    rw [BitVec.sub_sub]
    rfl
  constructor
  case stackIn => exact ⟨(r 2 - 17488#64, 17368), by simp, by rw [low]; region⟩
  case stateIn => exact ⟨_, .head _, .refl⟩
  case oneIn => exact ⟨(r 2 - 17488#64, 17368), by simp, by region⟩
  case twoIn => exact ⟨(r 2 - 17488#64, 17368), by simp, by region⟩
  all_goals
    try rw [low]
    first
      | region
      | exact stateTaken
      | exact taken_part taken (by region)

set_option maxRecDepth 65536 in
/-- The reason, and the message in the stream. -/
theorem heavyPrinted (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488)
    (stateGap : Apart (r 2 - 17488#64, 17488) (r 11, 72))
    (texts : Constant p coreRV64ContextTextsBase coreRV64ContextTexts m)
    (cover : CheckWitness.RejectCover p lib H) (streams : lib.Covers (streamLibrary H M))
    (room : ∃ k, H.room m (k + 11)) (start : Closing p lib H cell c r m u m) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 894#64, u, m⟩
      (Reached (coreRV64ContextualCheckBlockBase + 982#64)
        (HeavyPrinted p lib H M cell r m)) := by
  obtain ⟨⟨host, code, -⟩, u2, u9, -, u21, kept, later, -, fresh⟩ := start
  have desk := heavyPlaces stack stackTaken stateGap fresh
  have begun : Texts p H (lower r) 0 [] m m := .start .refl
  have code' := code .contextualCheckBlock
  have one := texts.text 80 14 (by decide) rfl (by decide) (by decide)
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have low : r 2 - 800#64 - 16384#64 = r 2 - 17184#64 := by rw [BitVec.sub_sub]; rfl
  rv_run code'
  rv_heap (desk.reason (cell := cell) begun host code cover.heaps cover.texts one (by omega)
    (begun.room room 1 (by omega))) with q out same keeps ⟨step, x, x1, xs, now⟩
  have fresh := fresh.since step (by simpa using ⟨desk.stateOne.symm, desk.stateGap⟩)
  rv_run code'
  rv_heap (now.create (a := r 2 - 504#64) (sp := r 2 - 800#64) streams (by rw [low]; region)
    (by rw [low]; exact taken_part stackTaken (by region))
    ⟨(r 2 - 17488#64, 17368), by simp, by rw [low]; region⟩ (by region)
    (taken_part stackTaken (by region)) ⟨(r 2 - 17488#64, 17368), by simp, by region⟩
    (by rw [low]; region) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, x1]
      exact ⟨by region, by rw [low]; region⟩)) with q out same keeps ⟨step, now⟩
  have fresh := fresh.since step (by
    simpa using ⟨stateGap.mono (by region), by rw [low]; exact stateGap.mono (by region)⟩)
  rv_run code'
  refine leads_pause (known := fun fin => Changes [(r 2 - 632#64, 40)] out fin ∧
    (readLE fin (r 2 - 616#64) 8 = 0x93bbc8#64 ∧ readLE fin (r 2 - 608#64) 8 = 0x12d25c#64 ∧
      readLE fin (r 2 - 600#64) 8 = 0x6240e#64) ∧ Host p lib cell fin ∧
    Linked p CoreBlockRV64.image fin ∧ Later p m fin ∧
    Constant p coreRV64ContextTextsBase coreRV64ContextTexts fin)
    ⟨by region, ⟨by rv_fact, by rv_fact, by rv_fact⟩, by assumption, by assumption, by assumption,
      by assumption⟩ ?_
  clear host code code' later texts one guard bytes slotValue slotFixed
  rintro fin ⟨stores, ⟨name, first, second⟩, host, code, later, texts⟩
  have code' := code .contextualCheckBlock
  have place : Part (r 2 - 632#64, 40) (r 2 - 17488#64, 17368) := by region
  have used : H.Owned m (r 2 - 632#64) 40 := taken_part stackTaken (place.trans (by region))
  have fresh := fresh.since (.changes stores (by simpa using now.texts.step.owned used))
    (by simpa using by region)
  have now := now.stores stores
    (changes_frozen stores (by
      simpa using (show Owned p.readable p.writable 8 (r 2 - 632#64, 40) by region).write))
    (by simpa using .inr place) (by simpa [x1] using by region)
    (by simpa using by region) (by simpa using used)
  rv_heap (now.print (a := r 2 - 504#64) (sp := r 2 - 800#64) (d := r 2 - 616#64) streams
    (by rw [low]; region)
    (by rw [low]; exact taken_part stackTaken (by region))
    ⟨(r 2 - 17488#64, 17368), by simp, by rw [low]; region⟩
    ⟨(r 2 - 17488#64, 17368), by simp, by region⟩ (by rw [low]; region) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, x1]
      exact ⟨by region, by rw [low]; region⟩) texts (by region) name (by rv_fact) (by rv_fact)
    (now.texts.room room 4 (by omega))) with q out same keeps ⟨step, bs, now⟩
  have fresh := fresh.since step (by
    simpa using ⟨stateGap.mono (by region), by rw [low]; exact stateGap.mono (by region)⟩)
  refine .done ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, by assumption, by assumption, by assumption, fresh,
    x, bs, x1, by omega, now⟩
  case refine_6 => dsimp only; rv_keeps
  all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The message is copied out of the stream, and the stream is destroyed. -/
theorem heavyWritten (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488)
    (stateGap : Apart (r 2 - 17488#64, 17488) (r 11, 72)) (stateTaken : H.Owned m (r 11) 72)
    (streams : lib.Covers (streamLibrary H M))
    (room : ∃ k, H.room m (k + 11)) (known : HeavyPrinted p lib H M cell r m u heap) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 982#64, u, heap⟩
      (Reached (coreRV64ContextualCheckBlockBase + 1008#64)
        (HeavyWritten p lib H cell r m)) := by
  obtain ⟨u2, u8, u9, u21, u24, kept, host, code, later, fresh, x, bs, x1, xs, now⟩ := known
  have code' := code .contextualCheckBlock
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have low : r 2 - 800#64 - 16384#64 = r 2 - 17184#64 := by rw [BitVec.sub_sub]; rfl
  have lowStack : Owned p.readable p.writable 16 (r 2 - 800#64 - 16384#64, 16384) := by
    rw [low]
    region
  have lowTaken : H.Owned m (r 2 - 800#64 - 16384#64) 16384 := by
    rw [low]
    exact taken_part stackTaken (by region)
  have lowIn : ∃ s ∈ lower r, Part (r 2 - 800#64 - 16384#64, 16384) s :=
    ⟨(r 2 - 17488#64, 17368), by simp, by rw [low]; region⟩
  have lowGap : Apart (r 2 - 800#64 - 16384#64, 16384) (r 2 - 504#64, 376) := by
    rw [low]
    region
  rv_run code'
  rv_heap (now.text (a := r 2 - 504#64) (sp := r 2 - 800#64) (d := r 2 - 696#64) streams lowStack
    lowTaken lowIn (by region) (taken_part stackTaken (by region))
    ⟨(r 2 - 17488#64, 17368), by simp, by region⟩ (by rw [low]; region) (by region) lowGap (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, x1]
      exact ⟨by region, by rw [low]; region⟩) (now.texts.room room 4 (by omega)))
    with q out same keeps ⟨step, y, y1, ys, now⟩
  have fresh := fresh.since step (by
    simpa using ⟨stateGap.mono (by region), by rw [low]; exact stateGap.mono (by region)⟩)
  have new := now.new
  rv_run code'
  rv_heap (now.destroy (a := r 2 - 504#64) (sp := r 2 - 800#64) streams lowStack lowTaken lowIn
    ⟨(r 2 - 17488#64, 17368), by simp, by region⟩ lowGap (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, x1, y1]
      exact ⟨⟨by region, by rw [low]; region⟩, by region, by rw [low]; region⟩))
    with q out same keeps ⟨step, now⟩
  have fresh := fresh.past step
    (by simpa using ⟨stateGap.mono (by region), by rw [low]; exact stateGap.mono (by region)⟩)
    fun g gone => (new g gone).apart stateTaken
  refine .done ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, by assumption, by assumption, by assumption, fresh,
    x, y, x1, y1, xs, ys, now⟩
  case refine_6 => dsimp only; rv_keeps
  all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The rejection is recorded, and the strings are returned. -/
theorem heavyEnded (cover : CheckWitness.RejectCover p lib H)
    (desk : Desk p H (lower r) (r 2 - 800#64) (r 11) (r 2 - 664#64) (r 2 - 696#64) m)
    (room : ∃ k, H.room m (k + 11)) (known : HeavyWritten p lib H cell r m u heap) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1008#64, u, heap⟩
      (Reached (coreRV64ContextualCheckBlockBase + 330#64) (FaultDone p lib H cell 11 r m)) := by
  obtain ⟨u2, u8, u9, u18, u21, kept, host, code, later, fresh, x, y, x1, y1, xs, ys, now⟩ := known
  have code' := code .contextualCheckBlock
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  rv_run code'
  rv_heap (desk.invalid .block (cell := cell) now x1 y1 ⟨xs, ys⟩ fresh host code
    cover.heaps (now.room room 2 (by omega))) with q out same keeps ⟨q10, _, now⟩
  rv_run code'
  obtain ⟨u', v', _, _, texts⟩ := now.texts
  rv_heap (texts.dispose (cell := cell) (by simp) y1 host code cover.heaps desk.stack
    desk.stackTaken desk.two desk.twoGap) with q out same keeps step
  have now := now.pop (us := []) desk step (by simpa [x1] using desk.oneGap)
  obtain ⟨u', v', _, _, texts⟩ := now.texts
  rv_run code'
  rv_heap (texts.dispose (cell := cell) (by simp) x1 host code cover.heaps desk.stack
    desk.stackTaken desk.one desk.oneGap) with q out same keeps step
  have now := now.pop (us := []) desk step (by simp)
  rv_run code' 330
  refine .done ⟨rfl, ?_, ?_, ?_, ?_, by assumption, by assumption, by assumption, now.finish.1,
    now.finish.2⟩
  case refine_4 => dsimp only; rv_keeps
  all_goals rv_fact

/-- The rejection of a block over the weight limit. -/
theorem Closing.heavy (site : Site p H P a rest b r m) (cover : CheckWitness.RejectCover p lib H)
    (streams : lib.Covers (streamLibrary H M)) (now : Closing p lib H cell c r m u heap)
    (room : ∃ k, H.room m (k + (c + 11)))
    (next : ∀ u heap, Halted p lib H cell (c + 11) 0#64 r m u heap →
      RejectedState p H (r 11) 1#64 m heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 330#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 894#64, u, heap⟩ post := by
  have stack := site.stack
  have stackTaken := now.step.owned site.stackTaken
  have stateGap := site.stateGap
  have old := now.saved.host
  have room := now.step.left room
  have start : Closing p lib H cell 0 r heap u heap :=
    { now with
      later := .refl
      step := .refl }
  refine (heavyPrinted stack stackTaken stateGap (site.texts.frozen now.later) cover streams room
    start).bind ?_
  rintro ⟨_, w, fin⟩ ⟨pc, known⟩
  dsimp only at pc known
  subst pc
  refine (heavyWritten stack stackTaken stateGap now.fresh.taken streams room known).bind ?_
  rintro ⟨_, w, fin⟩ ⟨pc, known⟩
  dsimp only at pc known
  subst pc
  refine (heavyEnded cover (heavyPlaces stack stackTaken stateGap now.fresh) room known).bind ?_
  rintro ⟨_, w, fin⟩ ⟨pc, w2, w21, w20, kept, host, code, later, step, rejected⟩
  dsimp only at pc w2 w21 w20 kept host code later step rejected
  subst pc
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := old
  have saved := now.saved.copied host code (step.copy (taken_part stackTaken
    (show Part (r 2 - 120#64, 120) _ by region))
    (by simpa using ⟨(stateGap.mono (by region)).symm, by region⟩))
    (fixed_copy later guardFixed)
  refine next w fin ⟨saved, w2, w21, w20, kept, now.later.trans later,
    now.step.trans step (by simp) ?_⟩ (rejected.before now.step)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨.inl ⟨_, .inl rfl, .refl⟩, .inl ⟨(r 2 - 17488#64, 17488), by simp, by region⟩⟩

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
