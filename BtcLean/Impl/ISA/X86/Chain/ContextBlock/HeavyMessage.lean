import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Reject
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Refusing
import BtcLean.Impl.ISA.X86.Chain.StreamTexts

/-!
  # The message for a heavy block in ContextualCheckBlock of Core on x86-64

  The program prints the message into a string stream, copies its text into a string and destroys
  the stream.

  Checked claims:
  * `Refusing.heavyPlaces`, `Refusing.heavyDeep`: the places of the rejection.
  * `heavyPrinted`: the message is in the stream.
  * `heavyWritten`: the message is a string, and the stream does not exist any more.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Desk FreshState Later Messaging StreamModel Text Texts
  changes_frozen taken_part)
open Invalid (Deep)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {M : StreamModel (user p)}
  {fs : Word} {m heap : Memory} {r u : Nat → Word} {g : Flags}

/-- The store of the return address by a call. -/
private theorem slot {v : Word} : Changes [(r 4 + 18446744073709550808#64 - 8#64, 8)] m
    (storeLE 8 m (r 4 + 18446744073709550800#64) v) := by region

/-- The places of the rejection. The message is the first string that the code builds. -/
theorem Refusing.heavyPlaces (h : Refusing p H r u m) :
    Desk (user p) H (lower r) (r 4 - 808#64) (r 6) (r 4 - 648#64) (r 4 - 616#64) m := by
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

/-- The places for the function that records the rejection. -/
theorem Refusing.heavyDeep (h : Refusing p H r u m) :
    Deep p H (lower r) (r 4 - 808#64) (r 6) (r 4 - 616#64) (r 4 - 648#64) m := by
  have stack := h.stack
  have taken := h.stackTaken
  have gap := h.stateGap
  have low : r 4 - 808#64 - 4288#64 = r 4 - 5096#64 := by
    rw [BitVec.sub_sub]
    rfl
  constructor
  all_goals rw [low]
  case taken => exact taken_part taken (by region)
  case inside => exact ⟨(r 4 - 17544#64, 17480), by simp, by region⟩
  all_goals region

/-- The places for the functions of the stream. -/
private theorem Refusing.streamPlaces (h : Refusing p H r u m) :
    Owned (reads p) (writes p) 16 (r 4 + 18446744073709550808#64 - 16400#64, 16400) ∧
    H.Owned m (r 4 + 18446744073709550808#64 - 16400#64) 16400 ∧
    (∃ q ∈ lower r, Part (streamDeep (r 4 + 18446744073709550808#64)) q) ∧
    Apart (streamDeep (r 4 + 18446744073709550808#64)) (r 4 + 18446744073709551176#64, 376) ∧
    Apart (streamDeep (r 4 + 18446744073709550808#64)) (r 6, 72) ∧
    ∃ q ∈ lower r, Part (r 4 + 18446744073709551176#64, 376) q := by
  have stack := h.stack
  have taken := h.stackTaken
  have gap := h.stateGap
  have low : r 4 + 18446744073709550808#64 - 16400#64 = r 4 - 17208#64 := by bv_omega
  rw [streamDeep, low]
  exact ⟨by region, taken_part taken (by region),
    ⟨(r 4 - 17544#64, 17480), by simp, by region⟩, by region, gap.mono (by region),
    (r 4 - 17544#64, 17480), by simp, by region⟩

/-- The message is in the stream. -/
def HeavyPrinted (p : Permissions) (H : Heap (UserData p)) (M : StreamModel (user p))
    (r : Nat → Word) (m : Memory) (w : Nat → Word) (out : Memory) : Prop :=
  (w 4 = r 4 - 808#64 ∧ w 5 = r 6 ∧ w 14 = r 4 - 440#64 ∧ Forward w) ∧
    Linked p CoreBlockAMD64.image out ∧ Later (user p) m out ∧ FreshState (user p) H (r 6) out ∧
    ∃ bs, Messaging (user p) H M (lower r) 4 (r 4 - 440#64) bs [] m out

/-- The message is a string on the stack, and the stream does not exist any more. -/
def HeavyWritten (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (m : Memory)
    (w : Nat → Word) (out : Memory) : Prop :=
  (w 4 = r 4 - 808#64 ∧ w 5 = r 6 ∧ w 3 = r 4 - 616#64 ∧ w 12 = r 4 - 648#64 ∧ Forward w) ∧
    Linked p CoreBlockAMD64.image out ∧ Later (user p) m out ∧ FreshState (user p) H (r 6) out ∧
    ∃ x : Text, x.at_ = r 4 - 648#64 ∧ x.size + 1 ≤ 57344 ∧
      Texts (user p) H (lower r) 8 [x] m out

section
variable (host : Host p lib fs) (h : Refusing p H r u m) (streams : lib.Covers (streamLibrary H M))
  (room : ∃ k, H.room m (k + 11))

include host streams room

include h in
set_option maxRecDepth 65536 in
/-- The message goes into a new stream. -/
theorem heavyPrinted :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 942#64, u, g, m, fs⟩
      (Reached (coreAMD64ContextualCheckBlockBase + 1056#64) fs (HeavyPrinted p H M r m)) := by
  have places := h.streamPlaces
  obtain ⟨code, stack, stackTaken, stateGap, fresh, -, -, body, -, u4, u5, df⟩ := h
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have start : Texts (user p) H (lower r) 0 [] m m := .start .refl
  have later : Later (user p) m m := .refl
  obtain ⟨deep, deepTaken, deepIn, gap, away, streamIn⟩ := places
  have code' := code .contextualCheckBlock
  x_run code'
  x_heap (leads_newStream (w4 := by x_fact) (push := slot) (stack := deep)
    (stackTaken := deepTaken) (stackIn := deepIn) (h := start) (cover := streams)
    (own := by region) (taken := taken_part stackTaken (by region))
    (inside := streamIn) (gap := gap) (off := by simp) (w7 := by x_fact))
    with q out same keeps ⟨step, now⟩
  have fresh := fresh.since step (by simpa using ⟨stateGap.mono (by region), away⟩)
  have code' := code .contextualCheckBlock
  have pair (x y : Word) : Lanes.apply (x, 0#64) (y, 0#64) .lowQ = (x, y) := rfl
  x_run code' 1051
  simp only [pair]
  have place : Part (r 4 - 584#64, 40) (r 4 - 17544#64, 17480) := by region
  have used : H.Owned m (r 4 - 584#64) 40 := taken_part stackTaken (by region)
  have cell : Owned (reads p) (writes p) 8 (r 4 - 584#64, 40) := by region
  refine leads_pause (known := fun fin => Changes [(r 4 - 584#64, 40)] out fin ∧
    (readLE fin (r 4 - 568#64) 8 = 0xc17505#64 ∧ readLE fin (r 4 - 560#64) 8 = 0x220720#64 ∧
      readLE fin (r 4 - 552#64) 8 = 0x709ea#64) ∧
    Linked p CoreBlockAMD64.image fin ∧ Later (user p) m fin ∧
    Literals p coreAMD64BodyTextsBase coreAMD64BodyTexts fin)
    ⟨by region, ⟨by x_fact, by x_fact, by x_fact⟩, by assumption, by assumption, by assumption⟩ ?_
  clear code code' later body
  rintro fin ⟨stores, ⟨name, first, second⟩, code, later, body⟩
  have fresh := fresh.since (.changes stores (by simpa using now.texts.step.owned used))
    (by simpa using stateGap.mono (by region))
  replace now := now.stores stores (changes_frozen stores (by simpa using cell.write))
    (by simpa using .inr place) (by simp) (by simpa using by region)
    (by simpa using used)
  have code' := code .contextualCheckBlock
  x_run code'
  x_heap (leads_printStream (w4 := by x_fact) (push := slot) (stack := deep)
    (stackTaken := deepTaken) (stackIn := deepIn) (h := now) (cover := streams)
    (d := r 4 + 18446744073709551048#64) (inside := streamIn) (gap := gap) (off := by simp)
    (texts := by x_fact) (list := by region) (name := by x_fact) (one := by x_fact)
    (two := by x_fact) (room := now.texts.room room 4 (by omega)) (w7 := by x_fact)
    (w6 := by x_fact) (w2 := by x_fact) (w1 := by x_fact))
    with q out same keeps ⟨step, bs, now⟩
  have fresh := fresh.since step (by simpa using ⟨stateGap.mono (by region), away⟩)
  have code' := code .contextualCheckBlock
  exact reached ⟨⟨by x_fact, by x_fact, by x_fact, by x_fact⟩, by assumption, by assumption, fresh,
    bs, by simpa only [subLiteral] using now⟩

include h in
set_option maxRecDepth 65536 in
/-- The text of the stream becomes a string, and the stream is destroyed. -/
theorem heavyWritten {w : Nat → Word} {g : Flags} (known : HeavyPrinted p H M r m w heap) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1056#64, w, g, heap, fs⟩
      (Reached (coreAMD64ContextualCheckBlockBase + 1096#64) fs (HeavyWritten p H r m)) := by
  have places := h.streamPlaces
  obtain ⟨-, stack, stackTaken, stateGap, ⟨-, stateTaken, -⟩, -⟩ := h
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨⟨w4, w5, w14, df⟩, code, later, fresh, bs, now⟩ := known
  obtain ⟨deep, deepTaken, deepIn, gap, away, streamIn⟩ := places
  have deepText : Apart (streamDeep (r 4 + 18446744073709550808#64)) (r 4 - 648#64, 32) := by
    have low : r 4 + 18446744073709550808#64 - 16400#64 = r 4 - 17208#64 := by bv_omega
    rw [streamDeep, low]
    region
  simp only [subLiteral] at now deepText
  have code' := code .contextualCheckBlock
  x_run code'
  x_heap (leads_streamText (w4 := by x_fact) (push := slot) (stack := deep)
    (stackTaken := deepTaken) (stackIn := deepIn) (h := now) (cover := streams)
    (d := r 4 + 18446744073709550968#64) (own := by region)
    (taken := taken_part stackTaken (by region))
    (inside := ⟨(r 4 - 17544#64, 17480), by simp, by region⟩) (gap := deepText)
    (away := by region) (gap' := gap) (off := by simp)
    (room := now.texts.room room 4 (by omega)) (w7 := by x_fact) (w6 := by x_fact)
    (keep := keep)) with q out same keeps ⟨step, x, x1, xs, now⟩
  have fresh := fresh.since step (by simpa using ⟨stateGap.mono (by region), away⟩)
  have new := now.new
  have code' := code .contextualCheckBlock
  x_run code'
  x_heap (leads_dropStream (w4 := by x_fact) (push := slot) (stack := deep)
    (stackTaken := deepTaken) (stackIn := deepIn) (h := now) (cover := streams)
    (inside := streamIn) (gap := gap) (off := by simpa [x1] using ⟨by region, deepText⟩)
    (w7 := by x_fact)) with q fin same keeps ⟨step, now⟩
  have fresh := fresh.past step (by simpa using ⟨stateGap.mono (by region), away⟩)
    fun g gone => (new g gone).apart stateTaken
  have code' := code .contextualCheckBlock
  exact reached ⟨⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩, by assumption,
    by assumption, fresh, x, by simpa only [subLiteral] using x1, xs, now⟩

end

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
