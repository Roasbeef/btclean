import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Fault
import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Refusing
import BtcLean.Impl.ISA.X86.Chain.CheckWitness.WitnessCover
import BtcLean.Impl.ISA.X86.Chain.PrintedTexts
import BtcLean.Impl.ISA.X86.Chain.StateInvalid

/-!
  # The rejections of CheckWitnessMalleation of Core on x86-64

  Each rejection prints the message, builds the reason and records both of them in the state.

  Checked claims:
  * `Refusing.places`, `Refusing.deep`: the places of a rejection.
  * `recorded_unexpected`, `recorded_nonce`, `recorded_mismatch`: the rejections record the code
    `BLOCK_MUTATED` in the state.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Desk Later Since Text Texts below taken_part)
open BtcLean.Impl.ISA.RV64.Chain.CheckWitness (Fault)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Invalid
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {m mid heap : Memory}
  {r u : Nat → Word} {g : Flags} {c : Nat} {x y : Text} {f : Fault}

/-- The address of the code. -/
def faultBase : Fault → Word
  | .unexpected => coreAMD64CheckWitnessMalleationBase + 274#64
  | .nonce => coreAMD64CheckWitnessMalleationBase + 501#64
  | .mismatch => coreAMD64CheckWitnessMalleationBase + 843#64

/-- The distance of the reason from the stack pointer of the caller. -/
abbrev reasonSlot : Fault → Word
  | .mismatch => 248#64
  | _ => 216#64

/-- The distance of the message. -/
abbrev messageSlot : Fault → Word
  | .mismatch => 280#64
  | _ => 248#64

private theorem stores (a : Word) {v : Word} : Changes [(a, 4)] m (storeLE 4 m a v) := by region

private theorem stored (a : Word) {v : Word} (small : (v.setWidth 32).setWidth 64 = v) :
    readLE (storeLE 4 m a v) a 4 = v := by
  x_fact
  rw [BitVec.ushiftRight_zero, small]

/-- The store of the return address by a call. -/
private theorem slot {v : Word} : Changes [(r 4 + 18446744073709551288#64 - 8#64, 8)] m
    (storeLE 8 m (r 4 + 18446744073709551280#64) v) := by region

/-- The places of a rejection. The message is the first string that the code builds. -/
theorem Refusing.places (h : Refusing p H r u m) (f : Fault) :
    Desk (user p) H (lower r) (r 4 - 328#64) (r 2) (r 4 - messageSlot f) (r 4 - reasonSlot f)
      m := by
  have stack := h.stack
  have taken := h.stackTaken
  have gap := h.stateGap
  have ⟨state, stateTaken, _, _, _⟩ := h.fresh
  change Owned (reads p) (writes p) 8 _ at state
  have low : r 4 - 328#64 - 4272#64 = r 4 - 4600#64 := by
    rw [BitVec.sub_sub]
    rfl
  cases f
  all_goals
    dsimp only [reasonSlot, messageSlot]
    constructor
    case stackIn => exact ⟨(r 4 - 16728#64, 16664), by simp, by rw [low]; region⟩
    case stateIn => exact ⟨_, .head _, .refl⟩
    case oneIn => exact ⟨(r 4 - 16728#64, 16664), by simp, by region⟩
    case twoIn => exact ⟨(r 4 - 16728#64, 16664), by simp, by region⟩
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

/-- The same places in the other order. -/
theorem turned {R : List (Word × Nat)} {sp st a b : Word} (h : Desk (user p) H R sp st a b m) :
    Desk (user p) H R sp st b a m :=
  ⟨h.1, h.2, h.3, h.two, h.twoTaken, h.twoIn, h.one, h.oneTaken, h.oneIn, h.state, h.stateTaken,
    h.stateIn, h.twoGap, h.oneGap, h.stateGap, h.slots.symm, h.stateTwo, h.stateOne⟩

/-- The places for the function that records the last rejection. -/
theorem Refusing.deep (h : Refusing p H r u m) :
    Deep p H (lower r) (r 4 - 328#64) (r 2) (r 4 - 248#64) (r 4 - 280#64) m := by
  have stack := h.stack
  have taken := h.stackTaken
  have gap := h.stateGap
  have low : r 4 - 328#64 - 4288#64 = r 4 - 4616#64 := by
    rw [BitVec.sub_sub]
    rfl
  constructor
  all_goals rw [low]
  case taken => exact taken_part taken (by region)
  case inside => exact ⟨(r 4 - 16728#64, 16664), by simp, by region⟩
  all_goals region

/-- The state has the verdict and the strings of the rejection still exist. -/
def Told (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (m : Memory)
    (c : Nat) (ts : List Text) (w : Nat → Word) (out : Memory) : Prop :=
  w 4 = r 4 - 328#64 ∧ Forward w ∧ Linked p CoreBlockAMD64.image out ∧ Later (user p) m out ∧
    Settled H (lower r) (r 2) 5#64 c ts m out

/-- The registers RBP and R12 hold the addresses of the two strings. -/
def Held (r w : Nat → Word) : Fault → Prop
  | .mismatch => w 5 = r 4 - 280#64 ∧ w 12 = r 4 - 248#64
  | _ => w 5 = r 4 - 216#64 ∧ w 12 = r 4 - 248#64

/-- The two strings of a rejection exist at their places. -/
def Both (p : Permissions) (H : Heap (UserData p)) (f : Fault) (r : Nat → Word) (m : Memory)
    (w : Nat → Word) (out : Memory) : Prop :=
  ∃ x y : Text, x.at_ = r 4 - messageSlot f ∧ y.at_ = r 4 - reasonSlot f ∧
    Held r w f ∧
    Told p H r m 7 [y, x] w out

/-- The two registers are read. -/
local macro "held" : tactic => `(tactic|
  (simp only [Held]
   exact ⟨by x_fact, by x_fact⟩))

set_option hygiene false in
/-- The message and the reason. The arguments are the rejection, the offset, the length and the
address of the reason. -/
local macro "two_strings " f:term:max o:num n:num a:num : tactic => `(tactic|
  (have desk := h.places $f
   obtain ⟨code, stack, stackTaken, stateGap, fresh, texts, formats, room, ⟨u3, u4, u5, df⟩⟩ := h
   have ⟨guard, guardFixed, keep, _, _⟩ := host
   have start : Texts (user p) H (lower r) 0 [] m m := .start .refl
   have later : Later (user p) m m := .refl
   have one := texts.text $o $n (by decide) (b := BitVec.ofNat 64 $a) rfl (by decide) (by decide)
   dsimp only [faultBase, reasonSlot, messageSlot] at desk ⊢
   simp only [subLiteral] at desk
   have code' := code .checkWitnessMalleation
   x_run code'
   x_heap (leads_madeText (a := .named) (sp := r 4 + 18446744073709551288#64) (w4 := by x_fact)
     (push := slot) (h := start) (own := desk.one) (taken := desk.oneTaken)
     (inside := desk.oneIn) (cover := cover.makers) (stack := by region)
     (stackTaken := taken_part stackTaken (by region))
     (stackIn := ⟨(r 4 - 16728#64, 16664), by simp, by region⟩) (gap := by region)
     (off := by simp) (args := by
       refine ⟨?_, by assumption, by simp only [↓readPut]; rfl, by assumption⟩
       simp only [↓readPut]
       decide)
     (room := start.room room 4 (by omega))) with q out same keeps ⟨step, x, x1, xs, now⟩
   have fresh := fresh.since step (by
     simpa using ⟨desk.stateOne.symm, stateGap.mono (by region)⟩)
   have stack : Owned (reads p) (writes p) 16 (r 4 + 18446744073709551288#64 - 4272#64, 4272) :=
     desk.stack
   have code' := code .checkWitnessMalleation
   x_run code'
   x_heap (leads_secondText host code cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
     (h := now) (x1 := x1) (texts := cover.texts) (text := one) (small := by decide)
     (room := now.room room 1 (by omega))) with q out same keeps ⟨step, y, y1, ys, now⟩
   have fresh := fresh.since step (by simpa using ⟨desk.stateTwo.symm, desk.stateGap⟩)
   have code' := code .checkWitnessMalleation))

set_option hygiene false in
/-- The code of `ValidationState::Invalid`. The argument is the offset of the code after it. -/
local macro "record_inline " t:num : tactic => `(tactic|
  (have state : Owned (reads p) (writes p) 8 (r 2, 72) := desk.state
   x_run code'
   obtain ⟨now, reason, message⟩ :=
     desk.stored now x1 y1 fresh (stores (r 2 + 4#64)) (stored _ (v := 5#64) (by decide))
   have before := fresh.message
   have taken := (now.texts.step.owned desk.stateTaken).field 40 8 (by decide)
   x_heap (leads_copyOne host code cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
     (h := now) (x1 := x1) (y1 := y1) (t := y) (w6 := by simp only [↓readPut, y1])
     (mem := .head _) (small := by omega) (empty := reason)
     (room := now.texts.room room 1 (by omega))) with q out same keeps ⟨step, u, u1, us, now⟩
   have hold := step.copy taken (by
     simpa using ⟨by region, desk.stateGap.mono_right (by region)⟩)
   have message : readLE out (r 2 + 40#64) 8 = r 2 + 56#64 := by x_fact
   have code' := code .checkWitnessMalleation
   x_run code'
   x_heap (leads_copyTwo host code cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
     (h := now) (x1 := x1) (y1 := y1) (u1 := u1) (t := x) (w6 := by simp only [↓readPut, x1])
     (mem := .tail _ (.head _)) (small := by omega) (empty := message)
     (room := now.texts.room room 1 (by omega))) with q out same keeps ⟨step, v, v1, vs, now⟩
   have mode := now.mode
   have code' := code .checkWitnessMalleation
   x_run code' $t
   have now := settled desk now x1 y1 u1 v1 (by omega) (stores (r 2))
     (stored _ (v := 1#64) (by decide))
   x_run code' $t
   exact reached ⟨x, y, by simpa only [messageSlot, subLiteral] using x1,
     by simpa only [reasonSlot, subLiteral] using y1,
     by held, by x_fact, by x_fact, by assumption, by assumption, now⟩))

section
variable (host : Host p lib fs) (cover : WitnessCover p lib H) (h : Refusing p H r u m)

include host cover h

set_option maxRecDepth 65536 in
/-- A transaction has witness data. -/
theorem recorded_unexpected :
    Leads p lib ⟨faultBase .unexpected, u, g, m, fs⟩
      (Reached (coreAMD64CheckWitnessMalleationBase + 363#64) fs (Both p H .unexpected r m)) := by
  two_strings .unexpected 71 18 0xc16a67
  record_inline 363

set_option maxRecDepth 65536 in
/-- The witness item has the wrong form. -/
theorem recorded_nonce :
    Leads p lib ⟨faultBase .nonce, u, g, m, fs⟩
      (Reached (coreAMD64CheckWitnessMalleationBase + 590#64) fs (Both p H .nonce r m)) := by
  two_strings .nonce 23 22 0xc16a37
  record_inline 590

set_option maxRecDepth 65536 in
/-- The commitment differs from the hash. -/
theorem recorded_mismatch :
    Leads p lib ⟨faultBase .mismatch, u, g, m, fs⟩
      (Reached (coreAMD64CheckWitnessMalleationBase + 909#64) fs fun w out =>
        w 0 = 0#64 ∧ Both p H .mismatch r m w out) := by
  have deep := h.deep
  two_strings .mismatch 46 24 0xc16a4e
  simp only [subLiteral] at deep
  x_run code'
  x_heap (leads_invalid (code := 5#64) .block host code cover.heaps (w4 := by x_fact)
    (push := slot) (desk := turned desk) (deep := deep) (h := reorder now (us := [x, y]) (.swap ..))
    (x1 := y1) (y1 := x1) (small := by omega) (fresh := fresh)
    (room := now.room room 2 (by omega)) (few := by decide))
    with q out same keeps ⟨q0, step3, now⟩
  have now := reorder_settled now (us := [y, x]) (.swap ..)
  have code' := code .checkWitnessMalleation
  refine reached ?_
  exact ⟨by x_fact, x, y, by simpa only [messageSlot, subLiteral] using x1,
    by simpa only [reasonSlot, subLiteral] using y1, by held, by x_fact, by x_fact,
    by assumption, by assumption, now⟩

end

end BtcLean.Impl.ISA.X86.Chain.CheckWitness
