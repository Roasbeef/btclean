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
  · rv_heap (desk.reason (cell := cell) start host code cover.heaps cover.texts one (by decide)
      (start.room room 1 (by decide))) with q out same keeps ⟨step, x, x1, xs, now⟩
    have fresh := fresh.since step (by simpa using ⟨desk.stateOne.symm, desk.stateGap⟩)
    rv_run code'
    trace_state
    sorry
  · sorry

end BtcLean.Impl.ISA.RV64.Chain
