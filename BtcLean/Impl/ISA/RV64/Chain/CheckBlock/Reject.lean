import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Frame

/-!
  # The rejections of CheckBlock in Core on RV64

  The function rejects a block with one of four fixed texts if the block has a wrong
  size, a wrong coinbase or too many signature operations.

  Checked claims:
  * `refused`: each rejection records the code `BLOCK_CONSENSUS` in the state and comes to
    the common end with the result false.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell : Word}

/-- The rejections. -/
inductive Fault where
  /-- The block has no transaction or is too large. -/
  | size
  /-- The first transaction is not a coinbase. -/
  | missing
  /-- A later transaction is a coinbase. -/
  | multiple
  /-- There are too many signature operations. -/
  | counts

/-- The address of the code. -/
abbrev Fault.base : Fault → Word
  | .size => coreRV64CheckBlockBase + 118#64
  | .missing => coreRV64CheckBlockBase + 574#64
  | .multiple => coreRV64CheckBlockBase + 510#64
  | .counts => coreRV64CheckBlockBase + 960#64

/-- The registers of a rejection. -/
structure FaultRegs (cell : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 368#64
  /-- The reason. -/
  u8 : u 8 = r 2 - 224#64
  /-- The address of the guard. -/
  u20 : u 20 = cell
  /-- The message. -/
  u22 : u 22 = r 2 - 192#64
  /-- The result false. -/
  u24 : u 24 = 0#64
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4] u r

/-- The ranges of a rejection. -/
abbrev desk (r : Nat → Word) : List (Word × Nat) :=
  [(r 11, 72), (r 2 - 224#64, 32), (r 2 - 192#64, 32), below (r 2 - 368#64)]

/-- The places of the reject paths. -/
theorem places (stack : Owned p.readable p.writable 16 (r 2 - 16752#64, 16752))
    (taken : H.Owned m (r 2 - 16752#64) 16752) (gap : Apart (r 2 - 16752#64, 16752) (r 11, 72))
    (fresh : FreshState p H (r 11) m) :
    Desk p H (desk r) (r 2 - 368#64) (r 11) (r 2 - 224#64) (r 2 - 192#64) m := by
  obtain ⟨state, stateTaken, _, _, _⟩ := fresh
  have low : r 2 - 368#64 - 4272#64 = r 2 - 4640#64 := by
    rw [BitVec.sub_sub]
    rfl
  constructor
  case stackIn => exact ⟨_, by simp, .refl⟩
  case stateIn => exact ⟨_, .head _, .refl⟩
  case oneIn => exact ⟨_, by simp, .refl⟩
  case twoIn => exact ⟨_, by simp, .refl⟩
  all_goals
    try rw [low]
    first
      | region
      | exact stateTaken
      | exact taken_part taken (by region)

/-- What a rejection starts with. The state has no verdict yet. -/
structure Refusing (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r u : Nat → Word) (m : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell m
  /-- The code. -/
  code : Linked p CoreBlockRV64.image m
  /-- The functions of the library. -/
  cover : CheckCover p lib H
  /-- The places. -/
  places : Desk p H (desk r) (r 2 - 368#64) (r 11) (r 2 - 224#64) (r 2 - 192#64) m
  /-- The state. -/
  fresh : FreshState p H (r 11) m
  /-- The texts. -/
  texts : Constant p coreRV64BlockTextsBase coreRV64BlockTexts m
  /-- There is room for four requests. -/
  room : ∃ k, H.room m (k + 4)
  /-- The registers. -/
  regs : Regs cell r u

/-- The state records the rejection and the strings of the function still exist. -/
structure FaultKnown (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The registers. -/
  regs : FaultRegs cell r u
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- The state and the strings. -/
  record : ∃ x y : Text, x.at_ = r 2 - 224#64 ∧ y.at_ = r 2 - 192#64 ∧
    Recorded p H (desk r) (r 11) 1#64 4 [y, x] m heap

set_option hygiene false in
/-- The two constructor calls. The arguments are the offsets and the lengths of the texts. -/
local macro "two_strings " o:num n:num o':num n':num : tactic => `(tactic|
  (obtain ⟨host, code, cover, desk, fresh, texts, room, ⟨u2, u9, u20, kept⟩⟩ := h
   have start : Texts p H (CheckBlock.desk r) 0 [] m m := .start .refl
   have later : Later p m m := .refl
   have code' := code .checkBlock
   have one := texts.text $o $n (by decide) rfl (by decide) (by decide)
   have two := texts.text $o' $n' (by decide) rfl (by decide) (by decide)
   have host' := host
   obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
   dsimp only [Fault.base]
   rv_run code'
   rv_heap (desk.reason (cell := cell) start host code cover.heaps cover.texts one (by omega)
     (start.room room 1 (by omega))) with q out same keeps ⟨step, x, x1, xs, now⟩
   have fresh := fresh.since step (by simpa using ⟨desk.stateOne.symm, desk.stateGap⟩)
   rv_run code'
   rv_heap (desk.message (cell := cell) now x1 host code cover.heaps cover.texts two (by omega)
     (now.room room 1 (by omega))) with q out same keeps ⟨step, y, y1, ys, now⟩
   have fresh := fresh.since step (by simpa using ⟨desk.stateTwo.symm, desk.stateGap⟩)))

set_option hygiene false in
/-- The call of `ValidationState::Invalid`. -/
local macro "record_call" : tactic => `(tactic|
  (rv_run code'
   rv_heap (desk.invalid .block (cell := cell) now x1 y1 ⟨by omega, by omega⟩ fresh host code
     cover.heaps (now.room room 2 (by omega))) with q out same keeps ⟨q10, _, now⟩
   rv_run code' 196
   refine .done ⟨rfl, ?_, by assumption, by assumption, by assumption, x, y, x1, y1, now⟩
   constructor
   case kept => dsimp only; rv_keeps
   all_goals rv_fact))

set_option maxRecDepth 65536 in
/-- The first transaction is not a coinbase. -/
theorem recorded_missing (h : Refusing p lib H cell r u m) :
    Leads p lib ⟨Fault.missing.base, u, m⟩
      (Reached (coreRV64CheckBlockBase + 196#64) (FaultKnown p lib H cell r m)) := by
  two_strings 112 14 128 24
  record_call

set_option maxRecDepth 65536 in
/-- A later transaction is a coinbase. -/
theorem recorded_multiple (h : Refusing p lib H cell r u m) :
    Leads p lib ⟨Fault.multiple.base, u, m⟩
      (Reached (coreRV64CheckBlockBase + 196#64) (FaultKnown p lib H cell r m)) := by
  two_strings 160 15 176 22
  record_call

set_option maxRecDepth 65536 in
/-- There are too many signature operations. -/
theorem recorded_counts (h : Refusing p lib H cell r u m) (u22 : u 22 = r 2 - 192#64) :
    Leads p lib ⟨Fault.counts.base, u, m⟩
      (Reached (coreRV64CheckBlockBase + 196#64) (FaultKnown p lib H cell r m)) := by
  two_strings 408 14 424 24
  record_call

set_option maxRecDepth 65536 in
/-- The block has no transaction or is too large. This rejection contains the code of
`ValidationState::Invalid`. -/
theorem recorded_size (h : Refusing p lib H cell r u m) (u24 : u 24 = 0#64) :
    Leads p lib ⟨Fault.size.base, u, m⟩
      (Reached (coreRV64CheckBlockBase + 196#64) (FaultKnown p lib H cell r m)) := by
  two_strings 72 14 88 18
  have state := desk.state
  rv_run code'
  refine leads_pause (known := fun fin => (Recording p H (CheckBlock.desk r) (r 11) 1#64 2
    [y, x] m fin ∧
    readLE fin (r 11 + 8#64) 8 = r 11 + 24#64 ∧ readLE fin (r 11 + 40#64) 8 = r 11 + 56#64) ∧
    Host p lib cell fin ∧ Linked p CoreBlockRV64.image fin ∧ Later p m fin)
    ⟨desk.stored now x1 y1 fresh (by region) (by rv_fact; rfl), by assumption, by assumption,
      by assumption⟩ ?_
  rintro fin ⟨⟨record, first, second⟩, host, code, later⟩
  have code' := code .checkBlock
  rv_heap (desk.copyReason (cell := cell) record x1 y1 (by omega) first host code cover.heaps
    (record.texts.room room 1 (by omega))) with q out same keeps ⟨step, u, u1, now⟩
  have second : readLE out (r 11 + 40#64) 8 = r 11 + 56#64 := by
    have := step.copy ((record.texts.step.owned desk.stateTaken).field 40 8 (by decide))
      (by simpa using ⟨by region, desk.stateGap.mono_right (by region)⟩)
    rv_fact
  rv_run code'
  rv_heap (desk.copyMessage (cell := cell) now x1 y1 u1 (by omega) second host code cover.heaps
    (now.texts.room room 1 (by omega))) with q out same keeps ⟨step, v, v1, now⟩
  have mode := now.mode
  rv_run code' 196
  rv_run code' 196
  refine .done ⟨rfl, ?_, by assumption, by assumption, by assumption, x, y, x1,
    y1,
    desk.recorded now x1 y1 u1 v1 (.store (off := 0) (.head _) (by decide)
      (BitVec.add_zero _).symm _ _) (by rv_fact; rfl)⟩
  constructor
  case kept => dsimp only; rv_keeps
  all_goals rv_fact

/-- The rejection is complete. The strings have cost `c` requests. -/
structure Refused (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (c : Nat)
    (S : List (Word × Nat)) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) :
    Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 368#64
  /-- The address of the guard. -/
  u20 : u 20 = cell
  /-- The result false. -/
  u24 : u 24 = 0#64
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4] u r
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- Only the state, the stack and new blocks have changed. -/
  step : Since H [] S c m heap
  /-- The state is rejected. -/
  rejected : RejectedState p H (r 11) 1#64 m heap

set_option maxRecDepth 65536 in
/-- The strings of a rejection are returned. -/
theorem returned (cover : CheckCover p lib H)
    (places : Desk p H (desk r) (r 2 - 368#64) (r 11) (r 2 - 224#64) (r 2 - 192#64) m)
    (known : FaultKnown p lib H cell r m u heap) :
    Leads p lib ⟨coreRV64CheckBlockBase + 196#64, u, heap⟩
      (Reached (coreRV64CheckBlockBase + 216#64) (Refused p lib H cell 4 (desk r) r m)) := by
  obtain ⟨⟨u2, u8, u20, u22, u24, kept⟩, host, code, later, x, y, x1, y1, now⟩ := known
  have code' := code .checkBlock
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  rv_run code'
  obtain ⟨u', v', _, _, texts⟩ := now.texts
  rv_heap (texts.dispose (cell := cell) (by simp) y1 host code cover.heaps places.stack
    places.stackTaken places.two places.twoGap) with q out same keeps step
  have now := now.pop (us := []) places step (by simpa [x1] using places.oneGap)
  obtain ⟨u', v', _, _, texts⟩ := now.texts
  rv_run code'
  rv_heap (texts.dispose (cell := cell) (by simp) x1 host code cover.heaps places.stack
    places.stackTaken places.one places.oneGap) with q out same keeps step
  have now := now.pop (us := []) places step (by simp)
  refine .done ⟨rfl, ?_, ?_, ?_, ?_, by assumption, by assumption, by assumption, now.finish.1,
    now.finish.2⟩
  case refine_4 => dsimp only; rv_keeps
  all_goals rv_fact

/-- Each rejection comes to the common end. -/
theorem refused (c : Fault) (h : Refusing p lib H cell r u m) (u22 : c = .counts →
    u 22 = r 2 - 192#64) (u24 : c = .size → u 24 = 0#64) :
    Leads p lib ⟨c.base, u, m⟩
      (Reached (coreRV64CheckBlockBase + 216#64) (Refused p lib H cell 4 (desk r) r m)) := by
  refine (show Leads p lib ⟨c.base, u, m⟩ (Reached (coreRV64CheckBlockBase + 196#64)
    (FaultKnown p lib H cell r m)) from ?_).bind ?_
  · cases c
    · exact recorded_size h (u24 rfl)
    · exact recorded_missing h
    · exact recorded_multiple h
    · exact recorded_counts h (u22 rfl)
  · rintro ⟨_, w, fin⟩ ⟨pc, known⟩
    dsimp only at pc known
    subst pc
    exact returned h.cover h.places known

end BtcLean.Impl.ISA.RV64.Chain.CheckBlock
