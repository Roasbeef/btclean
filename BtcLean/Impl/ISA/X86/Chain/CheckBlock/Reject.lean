import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Refused
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Refusing
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Size
import BtcLean.Impl.ISA.X86.Chain.CheckMerkleRoot

/-!
  # The rejections of CheckBlock in Core on x86-64

  The function rejects a block with one of four fixed texts if the block has a wrong
  size, a wrong coinbase or too many signature operations.

  Checked claims:
  * `refused`: each rejection records the code `BLOCK_CONSENSUS` in the state and comes to
    the common end with the result false.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Desk FreshState Later Since Text Texts below taken_part)
open BtcLean.Impl.ISA.RV64.Chain.CheckBlock (Fault)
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
private theorem slot {v : Word} : Changes [(r 4 + 18446744073709551272#64 - 8#64, 8)] m
    (storeLE 8 m (r 4 + 18446744073709551264#64) v) := by region

/-- The places of the reject paths. -/
theorem refusing (stack : Owned (reads p) (writes p) 16 (r 4 - 16744#64, 16744))
    (taken : H.Owned m (r 4 - 16744#64) 16752) (gap : Apart (r 4 - 16744#64, 16752) (r 6, 72))
    (fresh : FreshState (user p) H (r 6) m) (code : Linked p CoreBlockAMD64.image m)
    (texts : Literals p coreAMD64BlockTextsBase coreAMD64BlockTexts m)
    (room : ∃ k, H.room m (k + 4)) (regs : Regs r u) : Refusing p H r u m := by
  have ⟨state, stateTaken, _, _, _⟩ := fresh
  change Owned (reads p) (writes p) 8 _ at state
  have low : r 4 - 344#64 - 4272#64 = r 4 - 4616#64 := by
    rw [BitVec.sub_sub]
    rfl
  have low' : r 4 - 344#64 - 4288#64 = r 4 - 4632#64 := by
    rw [BitVec.sub_sub]
    rfl
  have places : Desk (user p) H (desk r) (r 4 - 344#64) (r 6) (r 4 - 136#64) (r 4 - 168#64) m := by
    constructor
    case stackIn => exact ⟨(r 4 - 4632#64, 4296), by simp, by rw [low]; region⟩
    case stateIn => exact ⟨_, .head _, .refl⟩
    case oneIn => exact ⟨_, .tail _ (.head _), .refl⟩
    case twoIn => exact ⟨_, .tail _ (.tail _ (.head _)), .refl⟩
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
  refine ⟨code, places, ⟨places.1, places.2, places.3, places.two, places.twoTaken, places.twoIn,
    places.one, places.oneTaken, places.oneIn, places.state, places.stateTaken, places.stateIn,
    places.twoGap, places.oneGap, places.stateGap, places.slots.symm, places.stateTwo,
    places.stateOne⟩, ⟨?_, ?_, ⟨(r 4 - 4632#64, 4296), by simp, ?_⟩, ?_, ?_, ?_⟩, by region,
    taken_part taken (by region), by region, fresh, texts, room, regs⟩
  all_goals rw [low']
  case refine_2 => exact taken_part taken (by region)
  all_goals region

/-- The state has the verdict and the strings still exist. -/
def Told (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (m : Memory) (x y : Text)
    (w : Nat → Word) (out : Memory) : Prop :=
  w 4 = r 4 - 344#64 ∧ w 3 = r 4 - 168#64 ∧ x.at_ = r 4 - 136#64 ∧ y.at_ = r 4 - 168#64 ∧
    Forward w ∧ Linked p CoreBlockAMD64.image out ∧ Later (user p) m out ∧
    Settled H (desk r) (r 6) 1#64 4 [y, x] m out

set_option hygiene false in
/-- The two constructor calls. The arguments are the offset of the first call and the offsets,
the lengths and the addresses of the message and of the reason. -/
local macro "two_strings " t:num o1:num n1:num a1:num o2:num n2:num a2:num : tactic => `(tactic|
  (obtain ⟨code, desk, turned, deep, low, lowTaken, lowGap, fresh, texts, room, ⟨u4, u5, df⟩⟩ := h
   have ⟨guard, guardFixed, keep, _, _⟩ := host
   have later : Later (user p) m m := .refl
   have code' := code .checkBlock
   dsimp only [faultBase]
   x_run code' $t
   refine leads_pause (known := fun mid => Changes [(r 4 - 344#64, 8)] m mid ∧
     Linked p CoreBlockAMD64.image mid ∧ Later (user p) m mid ∧
     readLE mid (r 4 - 344#64) 8 = r 4 - 136#64 ∧
     Literals p coreAMD64BlockTextsBase coreAMD64BlockTexts mid)
     ⟨by region, by assumption, by assumption, by x_fact, by assumption⟩ ?_
   clear code' code later texts
   rintro mid ⟨stores', code, later, spot, texts⟩
   have one := texts.text $o1 $n1 (by decide) (b := BitVec.ofNat 64 $a1) rfl (by decide) (by decide)
   have two := texts.text $o2 $n2 (by decide) (b := BitVec.ofNat 64 $a2) rfl (by decide) (by decide)
   have step0 : Since H [] [(r 4 - 344#64, 8)] 0 m mid :=
     .changes stores' (by simpa using lowTaken)
   have fresh := fresh.since step0 (by simpa using lowGap)
   have start : Texts (user p) H (CheckBlock.desk r) 0 [] m mid := .start (step0.parts (by
     simpa using .inr (.inr (.inr (by region)))))
   simp only [subLiteral] at desk turned deep
   have stack : Owned (reads p) (writes p) 16 (r 4 + 18446744073709551272#64 - 4272#64, 4272) :=
     desk.stack
   have code' := code .checkBlock
   x_run code'
   x_heap (leads_firstText host code cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
     (h := start) (texts := cover.texts) (text := one) (small := by decide)
     (room := start.room room 1 (by decide))) with q out same keeps ⟨step1, x, x1, xs, now⟩
   have mine := now.step.owned lowTaken
   have copy1 := step1.copy (step0.owned lowTaken) (by simpa using ⟨by region, by region⟩)
   have spot : readLE out (r 4 - 344#64) 8 = r 4 - 136#64 := by x_fact
   have fresh := fresh.since step1 (by simpa using ⟨desk.stateOne.symm, desk.stateGap⟩)
   have code' := code .checkBlock
   x_run code'
   x_heap (leads_secondText host code cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
     (h := now) (x1 := x1) (texts := cover.texts) (text := two) (small := by decide)
     (room := now.room room 1 (by decide))) with q out same keeps ⟨step2, y, y1, ys, now⟩
   have copy2 := step2.copy mine (by simpa using ⟨by region, by region⟩)
   have spot : readLE out (r 4 - 344#64) 8 = r 4 - 136#64 := by x_fact
   have fresh := fresh.since step2 (by simpa using ⟨desk.stateTwo.symm, desk.stateGap⟩)
   have code' := code .checkBlock))

set_option hygiene false in
/-- The call of `ValidationState::Invalid`. -/
local macro "record_call" : tactic => `(tactic|
  (x_run code'
   x_heap (leads_invalid (code := 1#64) .block host code cover.heaps (w4 := by x_fact)
     (push := slot) (desk := turned) (deep := deep) (h := reorder now (us := [x, y]) (.swap ..))
     (x1 := y1) (y1 := x1) (small := by omega) (fresh := fresh)
     (room := now.room room 2 (by decide)) (few := by decide))
     with q out same keeps ⟨q0, step3, now⟩
   have now := reorder_settled now (us := [y, x]) (.swap ..)
   have code' := code .checkBlock
   x_run code' 841
   exact reached ⟨by x_fact, by x_fact, x, y, by x_fact, by x_fact,
     by simpa only [subLiteral] using x1, by simpa only [subLiteral] using y1, by x_fact,
     by assumption, by assumption, now⟩))

set_option maxRecDepth 65536 in
/-- The strings of a rejection go back. The function has returned from `Invalid`. -/
theorem returned (host : Host p lib fs) (cover : RootCheckCover p lib H)
    (desk : Desk (user p) H (desk r) (r 4 - 344#64) (r 6) (r 4 - 136#64) (r 4 - 168#64) m)
    (u15 : u 15 = r 4 - 136#64) (u0 : u 0 = 0#64) (told : Told p H r m x y u mid) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 841#64, u, g, mid, fs⟩
      (Reached (coreAMD64CheckBlockBase + 64#64) fs (Refused p H 4 (CheckBlock.desk r) r m)) := by
  obtain ⟨u4, u3, x1, y1, df, code, later, now⟩ := told
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨_, _, _, _, _, _, texts⟩ := now.1
  simp only [subLiteral] at desk x1 y1
  have stack : Owned (reads p) (writes p) 16 (r 4 + 18446744073709551272#64 - 4272#64, 4272) :=
    desk.stack
  have code' := code .checkBlock
  x_run code'
  x_heap (leads_dropText (old := mid) (sp := r 4 + 18446744073709551272#64) host code
    cover.heaps (w4 := by x_fact) (push := slot) (h := texts) (x := y) (mem := by simp) (x1 := y1)
    (stack := stack) (stackTaken := desk.stackTaken) (own := desk.two) (gap := desk.twoGap))
    with q out same keeps step
  replace now := now.pop (us := []) (vs := [x]) desk step (by simpa [x1] using desk.oneGap)
  have ⟨_, _, _, _, _, _, texts⟩ := now.1
  have code' := code .checkBlock
  x_run code'
  x_heap (leads_dropText (old := out) (sp := r 4 + 18446744073709551272#64) host code
    cover.heaps (w4 := by x_fact) (push := slot) (h := texts) (x := x) (mem := by simp) (x1 := x1)
    (stack := stack) (stackTaken := desk.stackTaken) (own := desk.one) (gap := desk.oneGap))
    with q fin same keeps step
  replace now := now.pop (us := []) (vs := []) desk step (by simp)
  have code' := code .checkBlock
  x_run code' 64
  exact reached ⟨by x_fact, by x_fact, by x_fact, by assumption, by assumption, now.finish.1,
    now.finish.2.1⟩

set_option maxRecDepth 65536 in
/-- The strings of a rejection go back. The address of the message
is on the stack. -/
theorem returned_size (host : Host p lib fs) (cover : RootCheckCover p lib H)
    (desk : Desk (user p) H (desk r) (r 4 - 344#64) (r 6) (r 4 - 136#64) (r 4 - 168#64) m)
    (lowTaken : H.Owned m (r 4 - 344#64) 8) (low : Owned (reads p) (writes p) 8 (r 4 - 344#64, 8))
    (u14 : u 14 = 0#64) (spot : readLE mid (r 4 - 344#64) 8 = r 4 - 136#64)
    (told : Told p H r m x y u mid) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 335#64, u, g, mid, fs⟩
      (Reached (coreAMD64CheckBlockBase + 64#64) fs (Refused p H 4 (CheckBlock.desk r) r m)) := by
  obtain ⟨u4, u3, x1, y1, df, code, later, now⟩ := told
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨_, _, _, _, _, _, texts⟩ := now.1
  simp only [subLiteral] at desk x1 y1
  have stack : Owned (reads p) (writes p) 16 (r 4 + 18446744073709551272#64 - 4272#64, 4272) :=
    desk.stack
  have code' := code .checkBlock
  x_run code'
  x_heap (leads_dropText (old := mid) (sp := r 4 + 18446744073709551272#64) host code
    cover.heaps (w4 := by x_fact) (push := slot) (h := texts) (x := y) (mem := by simp) (x1 := y1)
    (stack := stack) (stackTaken := desk.stackTaken) (own := desk.two) (gap := desk.twoGap))
    with q out same keeps step
  have copy := drop_copy texts (by simp) step lowTaken (by region)
  have spot : readLE out (r 4 - 344#64) 8 = r 4 - 136#64 := by x_fact
  replace now := now.pop (us := []) (vs := [x]) desk step (by simpa [x1] using desk.oneGap)
  have ⟨_, _, _, _, _, _, texts⟩ := now.1
  have code' := code .checkBlock
  x_run code'
  x_heap (leads_dropText (old := out) (sp := r 4 + 18446744073709551272#64) host code
    cover.heaps (w4 := by x_fact) (push := slot) (h := texts) (x := x) (mem := by simp) (x1 := x1)
    (stack := stack) (stackTaken := desk.stackTaken) (own := desk.one) (gap := desk.oneGap))
    with q fin same keeps step
  replace now := now.pop (us := []) (vs := []) desk step (by simp)
  have code' := code .checkBlock
  x_run code' 64
  exact reached ⟨by x_fact, by x_fact, by x_fact, by assumption, by assumption, now.finish.1,
    now.finish.2.1⟩

/-- The call of the function that records the rejection has returned. -/
def Called (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (m : Memory)
    (w : Nat → Word) (out : Memory) : Prop :=
  w 15 = r 4 - 136#64 ∧ w 0 = 0#64 ∧ ∃ x y, Told p H r m x y w out

section
variable (host : Host p lib fs) (cover : RootCheckCover p lib H) (h : Refusing p H r u m)

include host cover h

set_option maxRecDepth 65536 in
/-- The first transaction is not a coinbase. -/
theorem recorded_missing :
    Leads p lib ⟨faultBase .missing, u, g, m, fs⟩
      (Reached (coreAMD64CheckBlockBase + 841#64) fs (Called p H r m)) := by
  two_strings 902 52 24 0xc1731d 77 14 0xc17336
  record_call

set_option maxRecDepth 65536 in
/-- A later transaction is a coinbase. -/
theorem recorded_multiple :
    Leads p lib ⟨faultBase .multiple, u, g, m, fs⟩
      (Reached (coreAMD64CheckBlockBase + 841#64) fs (Called p H r m)) := by
  two_strings 693 92 22 0xc17345 115 15 0xc1735c
  record_call

set_option maxRecDepth 65536 in
/-- There are too many signature operations. -/
theorem recorded_counts (spot : readLE m (r 4 - 344#64) 8 = r 4 - 136#64) :
    Leads p lib ⟨faultBase .counts, u, g, m, fs⟩
      (Reached (coreAMD64CheckBlockBase + 841#64) fs (Called p H r m)) := by
  two_strings 1492 131 24 0xc1736c 156 14 0xc17385
  record_call

set_option maxRecDepth 65536 in
/-- The block has no transaction or is too large. This rejection contains the code of
`ValidationState::Invalid`. -/
theorem recorded_size (u14 : u 14 = 0#64) :
    Leads p lib ⟨faultBase .size, u, g, m, fs⟩
      (Reached (coreAMD64CheckBlockBase + 335#64) fs fun w out =>
        w 14 = 0#64 ∧ readLE out (r 4 - 344#64) 8 = r 4 - 136#64 ∧
          ∃ x y, Told p H r m x y w out) := by
  two_strings 270 18 18 0xc172fb 37 14 0xc1730e
  have state : Owned (reads p) (writes p) 8 (r 6, 72) := desk.state
  x_run code'
  obtain ⟨now, reason, message⟩ :=
    desk.stored now x1 y1 fresh (stores (r 6 + 4#64)) (stored _ (v := 1#64) (by decide))
  have before := fresh.message
  have mine2 := now.texts.step.owned lowTaken
  have taken := (now.texts.step.owned desk.stateTaken).field 40 8 (by decide)
  x_heap (leads_copyOne host code cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
    (h := now) (x1 := x1) (y1 := y1) (t := y) (w6 := by simp only [↓readPut, y1])
    (mem := .head _) (small := by omega) (empty := reason)
    (room := now.texts.room room 1 (by decide))) with q out same keeps ⟨step, u, u1, us, now⟩
  have copy3 := step.copy mine2 (by simpa using ⟨by region, by region⟩)
  have spot : readLE out (r 4 - 344#64) 8 = r 4 - 136#64 := by x_fact
  have hold := step.copy taken (by simpa using ⟨by region, desk.stateGap.mono_right (by region)⟩)
  have message : readLE out (r 6 + 40#64) 8 = r 6 + 56#64 := by x_fact
  have mine3 := now.texts.step.owned lowTaken
  have code' := code .checkBlock
  x_run code'
  x_heap (leads_copyTwo host code cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
    (h := now) (x1 := x1) (y1 := y1) (u1 := u1) (t := x) (w6 := by simp only [↓readPut, x1])
    (mem := .tail _ (.head _)) (small := by omega) (empty := message)
    (room := now.texts.room room 1 (by decide))) with q out same keeps ⟨step, v, v1, vs, now⟩
  have copy4 := step.copy mine3 (by simpa using ⟨by region, by region⟩)
  have spot : readLE out (r 4 - 344#64) 8 = r 4 - 136#64 := by x_fact
  have mode := now.mode
  have code' := code .checkBlock
  x_run code' 335
  have now := settled desk now x1 y1 u1 v1 (by omega) (stores (r 6))
    (stored _ (v := 1#64) (by decide))
  x_run code' 335
  exact reached ⟨by x_fact, by x_fact, x, y, by x_fact, by x_fact,
    by simpa only [subLiteral] using x1, by simpa only [subLiteral] using y1, by x_fact,
    by assumption, by assumption, now⟩

/-- Each rejection comes to the common end. -/
theorem refused (f : Fault) (spot : f = .counts → readLE m (r 4 - 344#64) 8 = r 4 - 136#64)
    (u14 : f = .size → u 14 = 0#64) :
    Leads p lib ⟨faultBase f, u, g, m, fs⟩
      (Reached (coreAMD64CheckBlockBase + 64#64) fs (Refused p H 4 (desk r) r m)) := by
  have desk := h.places
  cases f
  case size =>
    exact from_there (recorded_size host cover h (u14 rfl))
      fun w g out ⟨w14, spot, x, y, told⟩ =>
        returned_size host cover desk h.lowTaken h.low w14 spot told
  case missing =>
    exact from_there (recorded_missing host cover h) fun w g out ⟨w15, w0, x, y, told⟩ =>
      returned host cover desk w15 w0 told
  case multiple =>
    exact from_there (recorded_multiple host cover h) fun w g out ⟨w15, w0, x, y, told⟩ =>
      returned host cover desk w15 w0 told
  case counts =>
    exact from_there (recorded_counts host cover h (spot rfl)) fun w g out ⟨w15, w0, x, y, told⟩ =>
      returned host cover desk w15 w0 told

end

end BtcLean.Impl.ISA.X86.Chain.CheckBlock
