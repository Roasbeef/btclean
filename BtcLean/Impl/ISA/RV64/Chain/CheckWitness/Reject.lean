import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Frame

/-!
  # The rejections of CheckWitnessMalleation of Core on RV64

  Each rejection builds the reason and prints the message, records both of them in the state
  and returns the two strings.

  Checked claims:
  * `recorded_unexpected`, `recorded_nonce`, `recorded_mismatch`: each rejection records the code
    `BLOCK_MUTATED` in the state.
  * `refused`: each rejection returns the two strings and comes to the common end with the result
    false.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell : Word}

/-- The rejections. -/
inductive Fault where
  /-- A transaction has witness data, but the block has no commitment. -/
  | unexpected
  /-- The witness stack of the first input is not one item of 32 bytes. -/
  | nonce
  /-- The commitment differs from the hash. -/
  | mismatch

/-- The address of the code. -/
abbrev Fault.base : Fault → Word
  | .unexpected => coreRV64CheckWitnessMalleationBase + 224#64
  | .nonce => coreRV64CheckWitnessMalleationBase + 410#64
  | .mismatch => coreRV64CheckWitnessMalleationBase + 676#64

/-- The distance of the reason from the stack pointer of the caller. -/
abbrev Fault.reason : Fault → Word
  | .unexpected => 208#64
  | .nonce => 208#64
  | .mismatch => 240#64

/-- The distance of the message. -/
abbrev Fault.message : Fault → Word
  | .unexpected => 240#64
  | .nonce => 240#64
  | .mismatch => 272#64

/-- The functions that the rejections call. -/
structure RejectCover (p : Permissions) (lib : Library) (H : Heap (Data p)) : Prop where
  /-- The allocator. -/
  heaps : lib.Covers (heapLibrary H)
  /-- `strlen`. -/
  texts : lib.Covers (textLibrary p)
  /-- The formatter. -/
  makers : lib.Covers (makerLibrary H)

/-- What a rejection starts with. -/
structure Refusing (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r u : Nat → Word) (m : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell m
  /-- The code. -/
  code : Linked p CoreBlockRV64.image m
  /-- The functions of the library. -/
  cover : RejectCover p lib H
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (r 2 - 16688#64, 16688)
  /-- It is in use. -/
  stackTaken : H.Owned m (r 2 - 16688#64) 16688
  /-- The state is not on the stack. -/
  stateGap : Apart (r 2 - 16688#64, 16688) (r 12, 72)
  /-- The state. -/
  fresh : FreshState p H (r 12) m
  /-- The texts. -/
  texts : Constant p coreRV64CommitmentTextsBase coreRV64CommitmentTexts m
  /-- There is room for seven requests. -/
  room : ∃ k, H.room m (k + 7)
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 304#64
  /-- The state. -/
  u8 : u 8 = r 12
  /-- The address of the guard. -/
  u18 : u 18 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps untouched u r

/-- The ranges that the rejections may change. The saved registers are not among them. -/
abbrev lower (r : Nat → Word) : List (Word × Nat) := [(r 12, 72), (r 2 - 16688#64, 16616)]

/-- The places of the reject paths. -/
theorem Refusing.places (h : Refusing p lib H cell r u m) (f : Fault) :
    Desk p H (lower r) (r 2 - 304#64) (r 12) (r 2 - f.reason) (r 2 - f.message) m := by
  have stack := h.stack
  have taken := h.stackTaken
  have gap := h.stateGap
  obtain ⟨state, stateTaken, _, _, _⟩ := h.fresh
  have low : r 2 - 304#64 - 4272#64 = r 2 - 4576#64 := by
    rw [BitVec.sub_sub]
    rfl
  cases f
  all_goals
    dsimp only [Fault.reason, Fault.message]
    constructor
    case stackIn => exact ⟨(r 2 - 16688#64, 16616), by simp, by rw [low]; region⟩
    case stateIn => exact ⟨_, .head _, .refl⟩
    case oneIn => exact ⟨(r 2 - 16688#64, 16616), by simp, by region⟩
    case twoIn => exact ⟨(r 2 - 16688#64, 16616), by simp, by region⟩
    all_goals
      try rw [low]
      first
        | region
        | exact stateTaken
        | exact taken_part taken (by region)

/-- The state records the rejection and the strings of the function still exist. Register `i`
leads to the reason and register `j` to the message. -/
structure FaultKnown (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (f : Fault) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 304#64
  /-- The two strings. -/
  slots : match f with
    | .mismatch => u 9 = r 2 - f.reason ∧ u 19 = r 2 - f.message ∧ u 8 = 0#64
    | _ => u 19 = r 2 - f.reason ∧ u 9 = r 2 - f.message
  /-- The address of the guard. -/
  u18 : u 18 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps untouched u r
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- The state and the strings. -/
  record : ∃ x y : Text, x.at_ = r 2 - f.reason ∧ y.at_ = r 2 - f.message ∧
    Recorded p H (lower r) (r 12) 5#64 7 [y, x] m heap

set_option hygiene false in
/-- The reason and the message. The arguments are the rejection, the offset and the length of the
reason. -/
local macro "two_strings " f:term:max o:num n:num : tactic => `(tactic|
  (have desk := h.places $f
   obtain ⟨host, code, cover, stack, stackTaken, stateGap, fresh, texts, room, u2, u8, u18,
     kept⟩ := h
   have start : Texts p H (lower r) 0 [] m m := .start .refl
   have later : Later p m m := .refl
   have code' := code .checkWitnessMalleation
   have one := texts.text $o $n (by decide) rfl (by decide) (by decide)
   have host' := host
   obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
   have low : r 2 - 304#64 - 16384#64 = r 2 - 16688#64 := by rw [BitVec.sub_sub]; rfl
   dsimp only [Fault.base, Fault.reason, Fault.message] at desk ⊢
   rv_run code'
   rv_heap (desk.reason (cell := cell) start host code cover.heaps cover.texts one (by omega)
     (start.room room 1 (by omega))) with q out same keeps ⟨step, x, x1, xs, now⟩
   have fresh := fresh.since step (by simpa using ⟨desk.stateOne.symm, desk.stateGap⟩)
   rv_run code'
   rv_heap (now.made (sp := r 2 - 304#64) .named cover.makers (by rw [low]; region)
     (by rw [low]; exact taken_part stackTaken (by region))
     ⟨(r 2 - 16688#64, 16616), by simp, by rw [low]; region⟩ desk.two desk.twoTaken desk.twoIn
     (by rw [low]; region) (by
       simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, x1]
       exact ⟨by region, by rw [low]; region⟩)
     (args := by
       dsimp only [Maker.Arguments]
       exact ⟨by rv_fact; decide, by rv_fact, by assumption⟩)
     (now.room room 4 (by omega))) with q out same keeps ⟨step, y, y1, ys, now⟩
   have fresh := fresh.since step (by
     simpa using ⟨desk.stateTwo.symm, by rw [low]; exact stateGap.mono (by region)⟩)))

/-- The end of the first part of a rejection. -/
abbrev Fault.half : Fault → Word
  | .mismatch => coreRV64CheckWitnessMalleationBase + 732#64
  | _ => coreRV64CheckWitnessMalleationBase + 310#64

set_option maxRecDepth 65536 in
/-- The commitment differs. This rejection calls `ValidationState::Invalid`. -/
theorem recorded_mismatch (h : Refusing p lib H cell r u m) :
    Leads p lib ⟨Fault.mismatch.base, u, m⟩
      (Reached Fault.mismatch.half (FaultKnown p lib H cell .mismatch r m)) := by
  two_strings .mismatch 96 24
  rv_run code'
  rv_heap (desk.invalid .block (cell := cell) now x1 y1 ⟨by omega, by omega⟩ fresh host code
    cover.heaps (now.room room 2 (by omega))) with q out same keeps ⟨q10, _, now⟩
  rv_run code' 732
  refine .done ⟨rfl, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, by assumption, by assumption, by assumption, x, y,
    x1, y1, now⟩
  case refine_6 => dsimp only; rv_keeps
  all_goals dsimp only [Fault.reason, Fault.message]; rv_fact

set_option hygiene false in
/-- The code of `ValidationState::Invalid` inside the function. -/
local macro "record_inline" : tactic => `(tactic|
  (have state := desk.state
   rv_run code'
   refine leads_pause (known := fun fin => (Recording p H (lower r) (r 12) 5#64 5 [y, x] m fin ∧
     readLE fin (r 12 + 8#64) 8 = r 12 + 24#64 ∧ readLE fin (r 12 + 40#64) 8 = r 12 + 56#64) ∧
     Host p lib cell fin ∧ Linked p CoreBlockRV64.image fin ∧ Later p m fin)
     ⟨desk.stored now x1 y1 fresh (by region) (by rv_fact; rfl), by assumption, by assumption,
       by assumption⟩ ?_
   rintro fin ⟨⟨record, first, second⟩, host, code, later⟩
   have code' := code .checkWitnessMalleation
   rv_heap (desk.copyReason (cell := cell) record x1 y1 (by omega) first host code cover.heaps
     (record.texts.room room 1 (by omega))) with q out same keeps ⟨step, u, u1, now⟩
   have second : readLE out (r 12 + 40#64) 8 = r 12 + 56#64 := by
     have := step.copy ((record.texts.step.owned desk.stateTaken).field 40 8 (by decide))
       (by simpa using ⟨by region, desk.stateGap.mono_right (by region)⟩)
     rv_fact
   rv_run code'
   rv_heap (desk.copyMessage (cell := cell) now x1 y1 u1 (by omega) second host code cover.heaps
     (now.texts.room room 1 (by omega))) with q out same keeps ⟨step, v, v1, now⟩
   have mode := now.mode
   rv_run code' 310
   rv_run code' 310
   refine .done ⟨rfl, ?_, ⟨?_, ?_⟩, ?_, ?_, by assumption, by assumption, by assumption, x, y,
     x1, y1, desk.recorded now x1 y1 u1 v1 (.store (off := 0) (.head _) (by decide)
       (BitVec.add_zero _).symm _ _) (by rv_fact; rfl)⟩
   case refine_5 => dsimp only; rv_keeps
   all_goals dsimp only [Fault.reason, Fault.message]; rv_fact))

set_option maxRecDepth 65536 in
/-- A transaction has witness data. -/
theorem recorded_unexpected (h : Refusing p lib H cell r u m) :
    Leads p lib ⟨Fault.unexpected.base, u, m⟩
      (Reached Fault.unexpected.half (FaultKnown p lib H cell .unexpected r m)) := by
  two_strings .unexpected 168 18
  record_inline

set_option maxRecDepth 65536 in
/-- The witness stack of the first input is not one item of 32 bytes. -/
theorem recorded_nonce (h : Refusing p lib H cell r u m) :
    Leads p lib ⟨Fault.nonce.base, u, m⟩
      (Reached Fault.nonce.half (FaultKnown p lib H cell .nonce r m)) := by
  two_strings .nonce 0 22
  record_inline

/-- The rejection is complete. -/
structure FaultDone (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 304#64
  /-- The address of the guard. -/
  u18 : u 18 = cell
  /-- The result. -/
  u8 : u 8 = 0#64
  /-- Registers that the function never touches. -/
  kept : Keeps untouched u r
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- Only the state, the stack and new blocks have changed. -/
  step : Since H [] (lower r) 7 m heap
  /-- The state is rejected. -/
  rejected : RejectedState p H (r 12) 5#64 m heap

set_option hygiene false in
/-- The return of the two strings. The argument is the last offset. -/
local macro "give_back" : tactic => `(tactic|
  (obtain ⟨u2, slots, u18, kept, host, code, later, x, y, x1, y1, now⟩ := known
   dsimp only [Fault.reason, Fault.message] at slots x1 y1 desk
   have code' := code .checkWitnessMalleation
   have host' := host
   obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
   dsimp only [Fault.half]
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
   rv_run code' 332
   refine .done ⟨rfl, ?_, ?_, ?_, ?_, by assumption, by assumption, by assumption, now.finish.1,
     now.finish.2⟩
   case refine_4 => dsimp only; rv_keeps
   all_goals rv_fact))

set_option maxRecDepth 65536 in
/-- The strings are returned. -/
theorem returned (f : Fault) (cover : RejectCover p lib H)
    (desk : Desk p H (lower r) (r 2 - 304#64) (r 12) (r 2 - f.reason) (r 2 - f.message) m)
    (known : FaultKnown p lib H cell f r m u heap) :
    Leads p lib ⟨f.half, u, heap⟩
      (Reached (coreRV64CheckWitnessMalleationBase + 332#64) (FaultDone p lib H cell r m)) := by
  cases f
  case mismatch =>
    obtain ⟨u9, u19, u8⟩ := known.slots
    give_back
  all_goals
    obtain ⟨u19, u9⟩ := known.slots
    give_back

/-- Each rejection comes to the common end. -/
theorem refused (f : Fault) (h : Refusing p lib H cell r u m) :
    Leads p lib ⟨f.base, u, m⟩
      (Reached (coreRV64CheckWitnessMalleationBase + 332#64) (FaultDone p lib H cell r m)) := by
  have first : Leads p lib ⟨f.base, u, m⟩ (Reached f.half (FaultKnown p lib H cell f r m)) := by
    cases f
    · exact recorded_unexpected h
    · exact recorded_nonce h
    · exact recorded_mismatch h
  refine first.bind ?_
  rintro ⟨_, w, fin⟩ ⟨pc, known⟩
  dsimp only at pc known
  subst pc
  exact returned f h.cover (h.places f) known

end BtcLean.Impl.ISA.RV64.Chain.CheckWitness
