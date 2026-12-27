import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.FaultDone
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Refusal
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Refusing
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Written
import BtcLean.Impl.ISA.RV64.Chain.Reject

/-!
  # The rejections of a lock time and of the height in ContextualCheckBlock of Core on RV64

  Each rejection builds the reason and the message, records both of them in the state and
  returns the two strings.

  Checked claims:
  * `refused`: each rejection records the code `BLOCK_CONSENSUS` and comes to the common end
    with the result false.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell : Word} {f : Fault}

/-- The places of the reject paths. -/
theorem Refusing.places (h : Refusing p lib H cell f r u m) :
    Desk p H (lower r) (r 2 - 800#64) (r 11) (r 2 - 632#64) (r 2 - 504#64) m := by
  have stack := h.stack
  have taken := h.stackTaken
  have gap := h.stateGap
  obtain ⟨state, stateTaken, _, _, _⟩ := h.fresh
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

set_option hygiene false in
/-- The reason and the message. The arguments are the texts of the reason, their offsets and
their lengths. -/
local macro "two_strings " t:ident o:num n:num o':num n':num : tactic => `(tactic|
  (have desk := h.places
   obtain ⟨host, code, cover, stack, stackTaken, stateGap, fresh, finality, texts, room, u2, u9,
     u21, short, kept⟩ := h
   have start : Texts p H (lower r) 0 [] m m := .start .refl
   have later : Later p m m := .refl
   have code' := code .contextualCheckBlock
   have one := $(t).text $o $n (by decide) rfl (by decide) (by decide)
   have two := texts.text $o' $n' (by decide) rfl (by decide) (by decide)
   have host' := host
   obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
   rv_run code'
   rv_heap (desk.reason (cell := cell) start host code cover.heaps cover.texts one (by omega)
     (start.room room 1 (by omega))) with q out same keeps ⟨step, x, x1, xs, now⟩
   have fresh := fresh.since step (by simpa using ⟨desk.stateOne.symm, desk.stateGap⟩)
   rv_run code'
   rv_heap (desk.message (cell := cell) now x1 host code cover.heaps cover.texts two (by omega)
     (now.room room 1 (by omega))) with q out same keeps ⟨step, y, y1, ys, now⟩
   have fresh := fresh.since step (by simpa using ⟨desk.stateTwo.symm, desk.stateGap⟩)))

set_option hygiene false in
/-- The strings are written. -/
local macro "strings_written" : tactic => `(tactic|
  (refine .done ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by assumption, by assumption, by assumption,
     fresh, x, y, x1, y1, by omega, by omega, now⟩
   case refine_6 => exact fun is => by rv_fact; exact short is
   case refine_7 => dsimp only; rv_keeps
   all_goals rv_fact))

set_option maxRecDepth 65536 in
/-- A transaction is not final. -/
theorem writtenFinality (h : Refusing p lib H cell .nonfinal r u m) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 230#64, u, m⟩
      (Reached (coreRV64ContextualCheckBlockBase + 264#64)
        (Written p lib H cell .nonfinal r m)) := by
  two_strings finality 0 17 0 21
  strings_written

set_option maxRecDepth 65536 in
/-- The first script differs from the script for the height. -/
theorem writtenHeight (h : Refusing p lib H cell .height r u m) (at_ : Word)
    (one : at_ = 572#64 ∨ at_ = 1316#64) (u24 : u 24 = r 2 - 504#64) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + at_, u, m⟩
      (Reached (coreRV64ContextualCheckBlockBase + 602#64)
        (Written p lib H cell .height r m)) := by
  rcases one with rfl | rfl
  · two_strings texts 24 13 40 33
    strings_written
  · two_strings texts 24 13 40 33
    rv_run code' 602
    strings_written

/-- The start of the code that records the rejection. -/
abbrev Fault.record : Fault → Word
  | .nonfinal => coreRV64ContextualCheckBlockBase + 264#64
  | .height => coreRV64ContextualCheckBlockBase + 602#64

/-- The start of the code that returns the strings. -/
abbrev Fault.back : Fault → Word
  | .nonfinal => coreRV64ContextualCheckBlockBase + 308#64
  | .height => coreRV64ContextualCheckBlockBase + 646#64

set_option hygiene false in
/-- The code of `ValidationState::Invalid` inside the function. The argument is the last
offset. -/
local macro "record_inline " e:num : tactic => `(tactic|
  (obtain ⟨u2, u8, u9, u24, u21, short, kept, host, code, later, fresh, x, y, x1, y1, xs, ys,
     now⟩ := known
   have state := desk.state
   have code' := code .contextualCheckBlock
   have host' := host
   obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
   dsimp only [Fault.record, Fault.back]
   rv_run code'
   refine leads_pause (known := fun fin => (Recording p H (lower r) (r 11) 1#64 2 [y, x] m fin ∧
     readLE fin (r 11 + 8#64) 8 = r 11 + 24#64 ∧ readLE fin (r 11 + 40#64) 8 = r 11 + 56#64) ∧
     Host p lib cell fin ∧ Linked p CoreBlockRV64.image fin ∧ Later p m fin)
     ⟨desk.stored now x1 y1 fresh (by region) (by rv_fact; rfl), by assumption, by assumption,
       by assumption⟩ ?_
   rintro fin ⟨⟨record, first, second⟩, host, code, later⟩
   have code' := code .contextualCheckBlock
   rv_heap (desk.copyReason (cell := cell) record x1 y1 xs first host code cover.heaps
     (record.texts.room room 1 (by omega))) with q out same keeps ⟨step, v, v1, now⟩
   have second : readLE out (r 11 + 40#64) 8 = r 11 + 56#64 := by
     have := step.copy ((record.texts.step.owned desk.stateTaken).field 40 8 (by decide))
       (by simpa using ⟨by region, desk.stateGap.mono_right (by region)⟩)
     rv_fact
   rv_run code'
   rv_heap (desk.copyMessage (cell := cell) now x1 y1 v1 ys second host code cover.heaps
     (now.texts.room room 1 (by omega))) with q out same keeps ⟨step, w, w1, now⟩
   have mode := now.mode
   rv_run code' $e
   rv_run code' $e
   refine .done ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, by assumption, by assumption, by assumption, x, y,
     x1, y1, desk.recorded now x1 y1 v1 w1 (.store (off := 0) (.head _) (by decide)
       (BitVec.add_zero _).symm _ _) (by rv_fact; rfl)⟩
   case refine_5 => exact fun is => by rv_fact; exact short is
   case refine_6 => dsimp only; rv_keeps
   all_goals rv_fact))

set_option maxRecDepth 65536 in
/-- The rejection is recorded. -/
theorem recorded (cover : CheckWitness.RejectCover p lib H)
    (desk : Desk p H (lower r) (r 2 - 800#64) (r 11) (r 2 - 632#64) (r 2 - 504#64) m)
    (room : ∃ k, H.room m (k + 4)) (known : Written p lib H cell f r m u heap) :
    Leads p lib ⟨f.record, u, heap⟩ (Reached f.back (FaultKnown p lib H cell f r m)) := by
  cases f
  · record_inline 308
  · record_inline 646

set_option hygiene false in
/-- The return of the two strings. -/
local macro "give_back" : tactic => `(tactic|
  (obtain ⟨u2, u8, u24, u21, short, kept, host, code, later, x, y, x1, y1, now⟩ := known
   have code' := code .contextualCheckBlock
   have host' := host
   obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
   dsimp only [Fault.back]
   rv_run code'
   obtain ⟨u', v', _, _, texts⟩ := now.texts
   rv_heap (texts.dispose (cell := cell) (by simp) y1 host code cover.heaps desk.stack
     desk.stackTaken desk.two desk.twoGap) with q out same keeps step
   have now := now.pop (us := []) desk step (by simpa [x1] using desk.oneGap)
   obtain ⟨u', v', _, _, texts⟩ := now.texts
   rv_run code'
   rv_heap (texts.dispose (cell := cell) (by simp) x1 host code cover.heaps desk.stack
     desk.stackTaken desk.one desk.oneGap) with q out same keeps step
   have now := now.pop (us := []) desk step (by simp)))

set_option hygiene false in
/-- The strings are returned. -/
local macro "strings_returned" : tactic => `(tactic|
  (refine .done ⟨rfl, ?_, ?_, ?_, ?_, by assumption, by assumption, by assumption, now.finish.1,
     now.finish.2⟩
   case refine_4 => dsimp only; rv_keeps
   all_goals rv_fact))

set_option maxRecDepth 65536 in
/-- The strings are returned. -/
theorem returned (cover : CheckWitness.RejectCover p lib H)
    (desk : Desk p H (lower r) (r 2 - 800#64) (r 11) (r 2 - 632#64) (r 2 - 504#64) m)
    (known : FaultKnown p lib H cell f r m u heap) :
    Leads p lib ⟨f.back, u, heap⟩
      (Reached (coreRV64ContextualCheckBlockBase + 330#64) (FaultDone p lib H cell 4 r m)) := by
  cases f
  · give_back
    rv_run code' 330
    strings_returned
  · give_back
    rv_run code' 330
    refine leads_branch (fun _ => ?_) fun no => absurd (BitVec.le_def.mp (short rfl)) no
    rv_run code' 330
    strings_returned

/-- Each rejection comes to the common end. -/
theorem refused {o : Word} (at_ : Refusal f o) (h : Refusing p lib H cell f r u m)
    (u24 : f = .height → u 24 = r 2 - 504#64) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + o, u, m⟩
      (Reached (coreRV64ContextualCheckBlockBase + 330#64) (FaultDone p lib H cell 4 r m)) := by
  have first : Leads p lib ⟨coreRV64ContextualCheckBlockBase + o, u, m⟩
      (Reached f.record (Written p lib H cell f r m)) := by
    cases at_
    · exact writtenFinality h
    · exact writtenHeight h _ (.inl rfl) (u24 rfl)
    · exact writtenHeight h _ (.inr rfl) (u24 rfl)
  refine first.bind ?_
  rintro ⟨_, w, fin⟩ ⟨pc, known⟩
  dsimp only at pc known
  subst pc
  refine (recorded h.cover h.places h.room known).bind ?_
  rintro ⟨_, w, fin⟩ ⟨pc, known⟩
  dsimp only at pc known
  subst pc
  exact returned h.cover h.places known

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
