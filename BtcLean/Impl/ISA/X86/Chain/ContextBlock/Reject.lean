import BtcLean.Impl.ISA.X86.Chain.CheckWitness.WitnessCover
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Refusal
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Refusing
import BtcLean.Impl.ISA.X86.Chain.Reject
import BtcLean.Impl.ISA.X86.Chain.StateInvalid

/-!
  # The rejections of ContextualCheckBlock of Core on x86-64

  The function builds a message and a reason and copies both of them into the state.

  Checked claims:
  * `Refusing.places`: the places of a rejection.
  * `recorded_nonfinal`, `recorded_differs`, `recorded_short`: the rejections record the code
    `BLOCK_CONSENSUS` in the state.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Later Since Text Texts below taken_part)
open CheckWitness (WitnessCover)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Invalid
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {m mid heap : Memory}
  {r u : Nat → Word} {g : Flags} {c : Nat} {x y : Text}

private theorem stores (a : Word) {v : Word} : Changes [(a, 4)] m (storeLE 4 m a v) := by region

private theorem stored (a : Word) {v : Word} (small : (v.setWidth 32).setWidth 64 = v) :
    readLE (storeLE 4 m a v) a 4 = v := by
  x_fact
  rw [BitVec.ushiftRight_zero, small]

/-- The store of the return address by a call. -/
private theorem slot {v : Word} : Changes [(r 4 + 18446744073709550808#64 - 8#64, 8)] m
    (storeLE 8 m (r 4 + 18446744073709550800#64) v) := by region

/-- The places of a rejection. The message is the first string that the code builds. -/
theorem Refusing.places (h : Refusing p H r u m) :
    RV64.Chain.Desk (user p) H (lower r) (r 4 - 808#64) (r 6) (r 4 - 440#64) (r 4 - 584#64) m := by
  have stack := h.stack
  have taken := h.stackTaken
  have gap := h.stateGap
  have ⟨state, stateTaken, _, _, _⟩ := h.fresh
  change Owned (reads p) (writes p) 8 _ at state
  have low : r 4 - 808#64 - 4272#64 = r 4 - 5080#64 := by
    rw [BitVec.sub_sub]
    rfl
  constructor
  case stackIn => exact ⟨(r 4 - 17544#64, 17480), by simp, by rw [low]; region⟩
  case stateIn => exact ⟨_, .head _, .refl⟩
  case oneIn => exact ⟨(r 4 - 17544#64, 17480), by simp, by region⟩
  case twoIn => exact ⟨(r 4 - 17544#64, 17480), by simp, by region⟩
  case stack => rw [low]; change Owned (reads p) (writes p) _ _; region
  case one => change Owned (reads p) (writes p) _ _; region
  case two => change Owned (reads p) (writes p) _ _; region
  all_goals
    try rw [low]
    first
      | exact state
      | exact stateTaken
      | exact taken_part taken (by region)
      | region

/-- The state has the verdict and the strings of the rejection still exist. -/
def Told (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (m : Memory)
    (c : Nat) (ts : List Text) (w : Nat → Word) (out : Memory) : Prop :=
  w 4 = r 4 - 808#64 ∧ Forward w ∧ Linked p CoreBlockAMD64.image out ∧ Later (user p) m out ∧
    Settled H (lower r) (r 6) 1#64 c ts m out

/-- The two strings of a rejection exist at their places. R13 has kept the value `v`. -/
def Both (p : Permissions) (H : Heap (UserData p)) (v : Word) (r : Nat → Word) (m : Memory)
    (w : Nat → Word) (out : Memory) : Prop :=
  ∃ x y : Text, x.at_ = r 4 - 440#64 ∧ y.at_ = r 4 - 584#64 ∧ w 3 = r 4 - 584#64 ∧
    w 14 = r 4 - 440#64 ∧ w 13 = v ∧ Told p H r m 4 [y, x] w out

set_option hygiene false in
/-- The message and the reason. The arguments are the two texts, their offsets, lengths and
addresses. -/
local macro "two_strings " t:ident o:num n:num a:num t':ident o':num n':num a':num : tactic =>
  `(tactic|
  (have desk := h.places
   obtain ⟨code, stack, stackTaken, stateGap, fresh, finality, height, body, room, u4, u5, df⟩ := h
   have ⟨guard, guardFixed, keep, _, _⟩ := host
   have start : Texts (user p) H (lower r) 0 [] m m := .start .refl
   have later : Later (user p) m m := .refl
   have one := ($t).text $o $n (by decide) (b := BitVec.ofNat 64 $a) rfl (by decide) (by decide)
   have two := ($t').text $o' $n' (by decide) (b := BitVec.ofNat 64 $a') rfl (by decide) (by decide)
   simp only [subLiteral] at desk
   have stack : Owned (reads p) (writes p) 16 (r 4 + 18446744073709550808#64 - 4272#64, 4272) :=
     desk.stack
   have code' := code .contextualCheckBlock
   x_run code'
   x_heap (leads_firstText host code cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
     (h := start) (texts := cover.texts) (text := one) (small := by decide)
     (room := start.room room 1 (by decide))) with q out same keeps ⟨step, x, x1, xs, now⟩
   have fresh := fresh.since step (by simpa using ⟨desk.stateOne.symm, desk.stateGap⟩)
   have code' := code .contextualCheckBlock
   x_run code'
   x_heap (leads_secondText host code cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
     (h := now) (x1 := x1) (texts := cover.texts) (text := two) (small := by decide)
     (room := now.room room 1 (by decide))) with q out same keeps ⟨step, y, y1, ys, now⟩
   have fresh := fresh.since step (by simpa using ⟨desk.stateTwo.symm, desk.stateGap⟩)
   have code' := code .contextualCheckBlock))

set_option hygiene false in
/-- The code of `ValidationState::Invalid`. The argument is the offset of the code after it. -/
local macro "record_inline " t:num : tactic => `(tactic|
  (have state : Owned (reads p) (writes p) 8 (r 6, 72) := desk.state
   x_run code'
   obtain ⟨now, reason, message⟩ :=
     desk.stored now x1 y1 fresh (stores (r 6 + 4#64)) (stored _ (v := 1#64) (by decide))
   have before := fresh.message
   have taken := (now.texts.step.owned desk.stateTaken).field 40 8 (by decide)
   x_heap (leads_copyOne host code cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
     (h := now) (x1 := x1) (y1 := y1) (t := y) (w6 := by simp only [↓readPut, y1])
     (mem := .head _) (small := by omega) (empty := reason)
     (room := now.texts.room room 1 (by omega))) with q out same keeps ⟨step, u', u1, us, now⟩
   have hold := step.copy taken (by
     simpa using ⟨by region, desk.stateGap.mono_right (by region)⟩)
   have message : readLE out (r 6 + 40#64) 8 = r 6 + 56#64 := by x_fact
   have code' := code .contextualCheckBlock
   x_run code'
   x_heap (leads_copyTwo host code cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
     (h := now) (x1 := x1) (y1 := y1) (u1 := u1) (t := x) (w6 := by simp only [↓readPut, x1])
     (mem := .tail _ (.head _)) (small := by omega) (empty := message)
     (room := now.texts.room room 1 (by omega))) with q out same keeps ⟨step, v, v1, vs, now⟩
   have mode := now.mode
   have code' := code .contextualCheckBlock
   x_run code' $t
   have now := settled desk now x1 y1 u1 v1 (by omega) (stores (r 6))
     (stored _ (v := 1#64) (by decide))
   x_run code' $t
   exact reached ⟨x, y, by simpa only [subLiteral] using x1, by simpa only [subLiteral] using y1,
     by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by assumption, by assumption, now⟩))

section
variable (host : Host p lib fs) (cover : WitnessCover p lib H) (h : Refusing p H r u m)

include host cover h

set_option maxRecDepth 65536 in
/-- A transaction is not final. -/
theorem recorded_nonfinal :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 287#64, u, g, m, fs⟩
      (Reached (coreAMD64ContextualCheckBlockBase + 377#64) fs (Both p H (u 13) r m)) := by
  two_strings body 0 21 0xc174e1 finality 0 17 0xc173b1
  record_inline 377

set_option maxRecDepth 65536 in
/-- The first script has another byte than the script for the height. -/
theorem recorded_differs (u14 : u 14 = r 4 - 440#64) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1768#64, u, g, m, fs⟩
      (Reached (coreAMD64ContextualCheckBlockBase + 1850#64) fs (Both p H (u 13) r m)) := by
  two_strings height 0 33 0xc15bc8 body 22 13 0xc174f7
  record_inline 1850

set_option maxRecDepth 65536 in
/-- The first script is too short. -/
theorem recorded_short (u14 : u 14 = r 4 - 440#64) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1928#64, u, g, m, fs⟩
      (Reached (coreAMD64ContextualCheckBlockBase + 1850#64) fs (Both p H (u 13) r m)) := by
  two_strings height 0 33 0xc15bc8 body 22 13 0xc174f7
  record_inline 1850

end

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
