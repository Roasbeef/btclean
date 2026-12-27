import BtcLean.Impl.ISA.RV64.Chain.Reject
import BtcLean.Impl.ISA.RV64.Chain.RootKnown

/-!
  # The rejections of `CheckMerkleRoot` in Core on RV64

  The function rejects a block for two reasons: the root differs from the header,
  or the list of transactions has equal pairs. The code of both rejections has the
  same form and other texts. The function contains the code of
  `ValidationState::Invalid`.

  Checked claims:
  * `rootRecorded`: both rejections record the code `BLOCK_MUTATED`, the reason
    and the message in the state.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {b : BtcLean.Block}
  {m mid heap : Memory} {r u : Nat → Word} {cell : Word}

/-- The rejections. -/
inductive RootFault where
  /-- The root differs from the header. -/
  | differs
  /-- The list has equal pairs. -/
  | mutated

/-- The address of the code. -/
abbrev RootFault.base : RootFault → Word
  | .differs => coreRV64CheckMerkleRootBase + 130#64
  | .mutated => coreRV64CheckMerkleRootBase + 250#64

/-- The registers of a rejection. -/
structure RootFaultRegs (cell : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 160#64
  /-- The reason. -/
  u8 : u 8 = r 2 - 120#64
  /-- The state. -/
  u9 : u 9 = r 11
  /-- The message. -/
  u18 : u 18 = r 2 - 88#64
  /-- The result false. -/
  u19 : u 19 = 0#64
  /-- The address of the guard. -/
  u20 : u 20 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r

/-- The ranges of a rejection. -/
abbrev rootDesk (r : Nat → Word) : List (Word × Nat) :=
  [(r 11, 72), (r 2 - 120#64, 32), (r 2 - 88#64, 32), below (r 2 - 160#64)]

/-- The places of the reject paths. -/
theorem RootCheckSite.desk (site : RootCheckSite p H b r m) :
    Desk p H (rootDesk r) (r 2 - 160#64) (r 11) (r 2 - 120#64) (r 2 - 88#64) m := by
  obtain ⟨_, stack, stackTaken, _, _, _, _, ⟨state, stateTaken, _, _, _⟩, stateGap, _, _⟩ := site
  have low : r 2 - 160#64 - 4272#64 = r 2 - 4432#64 := by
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
      | exact taken_part stackTaken (by region)

/-- The state records the rejection and the strings of the function still exist. -/
structure RootFaultKnown (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The registers. -/
  regs : RootFaultRegs cell r u
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- The state and the strings. -/
  record : ∃ x y : Text, x.at_ = r 2 - 120#64 ∧ y.at_ = r 2 - 88#64 ∧
    Recorded p H (rootDesk r) (r 11) 5#64 4 [y, x] m heap

set_option maxRecDepth 65536 in
/-- Both rejections. -/
theorem rootRecorded (c : RootFault) (host : Host p lib cell m)
    (code : Linked p CoreBlockRV64.image m) (cover : CheckCover p lib H)
    (desk : Desk p H (rootDesk r) (r 2 - 160#64) (r 11) (r 2 - 120#64) (r 2 - 88#64) m)
    (fresh : FreshState p H (r 11) m)
    (texts : Constant p coreRV64RootTextsBase coreRV64RootTexts m)
    (room : ∃ k, H.room m (k + 4)) (regs : RootCheckRegs cell r u) :
    Leads p lib ⟨c.base, u, m⟩
      (Reached (c.base + 78#64) (RootFaultKnown p lib H cell r m)) := by
  obtain ⟨u2, u8, u9, u19, u20, kept⟩ := regs
  have start : Texts p H (rootDesk r) 0 [] m m := .start .refl
  have later : Later p m m := .refl
  have code' := code .checkMerkleRoot
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  cases c
  all_goals
    dsimp only [RootFault.base]
    have one := texts.text 0 15 (by decide) (b := 9661752#64) rfl (by decide) (by decide)
    have two := texts.text 16 23 (by decide) (b := 9661768#64) rfl (by decide) (by decide)
    have one' := texts.text 40 18 (by decide) (b := 9661792#64) rfl (by decide) (by decide)
    have two' := texts.text 64 21 (by decide) (b := 9661816#64) rfl (by decide) (by decide)
    rv_run code'
  · rv_heap (desk.reason (cell := cell) start host code cover.heaps cover.texts one (by omega)
      (start.room room 1 (by omega))) with q out same keeps ⟨step, x, x1, xs, now⟩
    have fresh := fresh.since step (by simpa using ⟨desk.stateOne.symm, desk.stateGap⟩)
    rv_run code'
    rv_heap (desk.message (cell := cell) now x1 host code cover.heaps cover.texts two (by omega)
      (now.room room 1 (by omega))) with q out same keeps ⟨step, y, y1, ys, now⟩
    have fresh := fresh.since step (by simpa using ⟨desk.stateTwo.symm, desk.stateGap⟩)
    have state := desk.state
    rv_run code'
    refine leads_pause (known := fun fin => (Recording p H (rootDesk r) (r 11) 5#64 2 [y, x] m fin ∧
      readLE fin (r 11 + 8#64) 8 = r 11 + 24#64 ∧ readLE fin (r 11 + 40#64) 8 = r 11 + 56#64) ∧
      Host p lib cell fin ∧ Linked p CoreBlockRV64.image fin ∧ Later p m fin)
      ⟨desk.stored now x1 y1 fresh (by region) (by rv_fact; rfl), by assumption, by assumption,
        by assumption⟩ ?_
    rintro fin ⟨⟨record, first, second⟩, host, code, later⟩
    have code' := code .checkMerkleRoot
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
    rv_run code' 208
    rv_run code' 208
    refine .done ⟨rfl, ?_, by assumption, by assumption, by assumption, x, y, x1,
      y1,
      desk.recorded now x1 y1 u1 v1 (.store (off := 0) (.head _) (by decide)
        (BitVec.add_zero _).symm _ _) (by rv_fact; rfl)⟩
    constructor
    case kept => dsimp only; rv_keeps
    all_goals rv_fact
  · rv_heap (desk.reason (cell := cell) start host code cover.heaps cover.texts one' (by omega)
      (start.room room 1 (by omega))) with q out same keeps ⟨step, x, x1, xs, now⟩
    have fresh := fresh.since step (by simpa using ⟨desk.stateOne.symm, desk.stateGap⟩)
    rv_run code'
    rv_heap (desk.message (cell := cell) now x1 host code cover.heaps cover.texts two' (by omega)
      (now.room room 1 (by omega))) with q out same keeps ⟨step, y, y1, ys, now⟩
    have fresh := fresh.since step (by simpa using ⟨desk.stateTwo.symm, desk.stateGap⟩)
    have state := desk.state
    rv_run code'
    refine leads_pause (known := fun fin => (Recording p H (rootDesk r) (r 11) 5#64 2 [y, x] m fin ∧
      readLE fin (r 11 + 8#64) 8 = r 11 + 24#64 ∧ readLE fin (r 11 + 40#64) 8 = r 11 + 56#64) ∧
      Host p lib cell fin ∧ Linked p CoreBlockRV64.image fin ∧ Later p m fin)
      ⟨desk.stored now x1 y1 fresh (by region) (by rv_fact; rfl), by assumption, by assumption,
        by assumption⟩ ?_
    rintro fin ⟨⟨record, first, second⟩, host, code, later⟩
    have code' := code .checkMerkleRoot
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
    rv_run code' 328
    rv_run code' 328
    refine .done ⟨rfl, ?_, by assumption, by assumption, by assumption, x, y, x1,
      y1,
      desk.recorded now x1 y1 u1 v1 (.store (off := 0) (.head _) (by decide)
        (BitVec.add_zero _).symm _ _) (by rv_fact; rfl)⟩
    constructor
    case kept => dsimp only; rv_keeps
    all_goals rv_fact

/-- The rejection is complete. -/
structure RootFaultDone (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The registers. -/
  regs : RootFaultRegs cell r u
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- Only the state, the stack and new blocks have changed. -/
  step : Since H [] (rootDesk r) 4 m heap
  /-- The state is rejected. -/
  rejected : RejectedState p H (r 11) 5#64 m heap

set_option maxRecDepth 65536 in
/-- The strings of the second rejection are returned with calls. -/
theorem rootMutatedEnd (cover : CheckCover p lib H)
    (desk : Desk p H (rootDesk r) (r 2 - 160#64) (r 11) (r 2 - 120#64) (r 2 - 88#64) m)
    (known : RootFaultKnown p lib H cell r m u heap) :
    Leads p lib ⟨RootFault.mutated.base + 78#64, u, heap⟩
      (Reached (coreRV64CheckMerkleRootBase + 40#64) (RootFaultDone p lib H cell r m)) := by
  obtain ⟨⟨u2, u8, u9, u18, u19, u20, kept⟩, host, code, later, x, y, x1, y1, now⟩ := known
  have code' := code .checkMerkleRoot
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  dsimp only [RootFault.base]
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
  rv_run code' 40
  refine .done ⟨rfl, ?_, by assumption, by assumption, by assumption, now.finish.1, now.finish.2⟩
  constructor
  case kept => dsimp only; rv_keeps
  all_goals rv_fact

/-- The first rejection after the return of the message. -/
structure RootFaultHalf (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The registers. -/
  regs : RootFaultRegs cell r u
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- The state and the reason. -/
  record : ∃ x : Text, x.at_ = r 2 - 120#64 ∧ Recorded p H (rootDesk r) (r 11) 5#64 4 [x] m heap

set_option maxRecDepth 65536 in
/-- The block of the message is returned by the code of the function. -/
theorem rootDiffersHalf (cover : CheckCover p lib H)
    (desk : Desk p H (rootDesk r) (r 2 - 160#64) (r 11) (r 2 - 120#64) (r 2 - 88#64) m)
    (known : RootFaultKnown p lib H cell r m u heap) :
    Leads p lib ⟨RootFault.differs.base + 78#64, u, heap⟩
      (Reached (coreRV64CheckMerkleRootBase + 228#64) (RootFaultHalf p lib H cell r m)) := by
  obtain ⟨⟨u2, u8, u9, u18, u19, u20, kept⟩, host, code, later, x, y, x1, y1, now⟩ := known
  have code' := code .checkMerkleRoot
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have own := desk.two
  have after (fin : Memory) (step : Since H y.blocks [below (r 2 - 160#64)] 0 heap fin) :
      Recorded p H (rootDesk r) (r 11) 5#64 4 [x] m fin :=
    now.pop (us := []) desk step (by simpa [x1] using desk.oneGap)
  dsimp only [RootFault.base]
  rcases now.shape (x := y) (by simp) with ⟨none, ptr⟩ | ⟨d, cap, one, ptr, ne, size, small, live⟩
  all_goals rw [y1] at ptr
  · rv_run code' 228
    refine .done ⟨rfl, ?_, host, code, later, x, x1, after _ (Texts.nothing none _)⟩
    constructor
    case kept => dsimp only; rv_keeps
    all_goals rv_fact
  · rw [y1] at ne size
    have low : r 2 - 88#64 + 16#64 = r 2 + 18446744073709551544#64 := by bv_omega
    rw [low] at ne size
    rv_run code' 228
    refine leads_branch (fun yes => absurd yes ne) fun _ => ?_
    rv_run code' 228
    rv_heap (Texts.delete (sp := r 2 - 160#64) (x := y) one live small cover.heaps desk.stack)
      with q out same keeps step
    refine .done ⟨rfl, ?_, by assumption, by assumption, by assumption, x, x1, after _ step⟩
    constructor
    case kept => dsimp only; rv_keeps
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The block of the reason is returned by the code of the function. -/
theorem rootDiffersEnd (cover : CheckCover p lib H)
    (desk : Desk p H (rootDesk r) (r 2 - 160#64) (r 11) (r 2 - 120#64) (r 2 - 88#64) m)
    (known : RootFaultHalf p lib H cell r m u heap) :
    Leads p lib ⟨coreRV64CheckMerkleRootBase + 228#64, u, heap⟩
      (Reached (coreRV64CheckMerkleRootBase + 40#64) (RootFaultDone p lib H cell r m)) := by
  obtain ⟨⟨u2, u8, u9, u18, u19, u20, kept⟩, host, code, later, x, x1, now⟩ := known
  have code' := code .checkMerkleRoot
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have own := desk.one
  have after (fin : Memory) (step : Since H x.blocks [below (r 2 - 160#64)] 0 heap fin) :=
    (now.pop (us := []) desk step (by simp)).finish
  rcases now.shape (x := x) (by simp) with ⟨none, ptr⟩ | ⟨d, cap, one, ptr, ne, size, small, live⟩
  all_goals rw [x1] at ptr
  · rv_run code' 40
    obtain ⟨step, rejected⟩ := after _ (Texts.nothing none _)
    refine .done ⟨rfl, ?_, host, code, later, step, rejected⟩
    constructor
    case kept => dsimp only; rv_keeps
    all_goals rv_fact
  · rw [x1] at ne size
    have low : r 2 - 120#64 + 16#64 = r 2 + 18446744073709551512#64 := by bv_omega
    rw [low] at ne size
    rv_run code' 40
    refine leads_branch (fun yes => absurd yes ne) fun _ => ?_
    rv_run code' 40
    rv_heap (Texts.delete (sp := r 2 - 160#64) (x := x) one live small cover.heaps desk.stack)
      with q out same keeps step
    rv_run code' 40
    obtain ⟨step, rejected⟩ := after _ step
    refine .done ⟨rfl, ?_, by assumption, by assumption, by assumption, step, rejected⟩
    constructor
    case kept => dsimp only; rv_keeps
    all_goals rv_fact

/-- Each rejection comes to the common end. -/
theorem rootReject (c : RootFault) (host : Host p lib cell m)
    (code : Linked p CoreBlockRV64.image m) (cover : CheckCover p lib H)
    (desk : Desk p H (rootDesk r) (r 2 - 160#64) (r 11) (r 2 - 120#64) (r 2 - 88#64) m)
    (fresh : FreshState p H (r 11) m)
    (texts : Constant p coreRV64RootTextsBase coreRV64RootTexts m)
    (room : ∃ k, H.room m (k + 4)) (regs : RootCheckRegs cell r u) :
    Leads p lib ⟨c.base, u, m⟩
      (Reached (coreRV64CheckMerkleRootBase + 40#64) (RootFaultDone p lib H cell r m)) := by
  refine (rootRecorded c host code cover desk fresh texts room regs).bind ?_
  rintro ⟨_, w, fin⟩ ⟨pc, known⟩
  dsimp only at pc known
  subst pc
  cases c with
  | mutated => exact rootMutatedEnd cover desk known
  | differs =>
    refine (rootDiffersHalf cover desk known).bind ?_
    rintro ⟨_, w, fin⟩ ⟨pc, known⟩
    dsimp only at pc known
    subst pc
    exact rootDiffersEnd cover desk known

end BtcLean.Impl.ISA.RV64.Chain
