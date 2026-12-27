import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Frame
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Site
import BtcLean.Impl.ISA.RV64.Chain.ByteVector
import BtcLean.Impl.ISA.RV64.Chain.Texts

/-!
  # The memory inside `AcceptBlockHeader` of Core on RV64

  The frame has room for the block hash and for two strings. The two strings of the state
  exist after a rejection.

  Checked claims:
  * `Inside.start`: the facts hold when the block hash is on the stack.
  * `Inside.step`: they survive a step that keeps the frame and the block hash.
  * `Inside.fresh`: a fresh state is still fresh if its bytes are the same.
  * `Inside.widen`: the facts allow more changes.
  * `Inside.less`: the requests have an upper bound.
  * `Inside.quiet`, `Inside.push`, `Inside.pop`: a step that leaves the strings alone, a step
    that builds a string and a step that returns one.
  * `Inside.args`: stores of arguments and small objects.
  * `Inside.placed`: the store of the result for the caller.
  * `Inside.index`: the index is the same.
  * `Inside.under`: the stack below the frame is in use.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- A string of the function is in one of these places. -/
def Slot (r : Nat → Word) (a : Word) : Prop :=
  a = r 2 - 184#64 ∨ a = r 2 - 152#64 ∨ a = r 12 + 8#64 ∨ a = r 12 + 40#64

/-- The stack below the frame. -/
abbrev deep (r : Nat → Word) : Word × Nat := (r 2 - 16928#64, 16384)

/-- The function has the block hash of `x` and the strings `ts`. Since the memory `m` at the
start only the ranges `R` and new blocks have changed. -/
structure Inside (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (x : BlockHeader) (R : List (Word × Nat)) (d : Nat) (ts : List Text) (r : Nat → Word)
    (m heap : Memory) : Prop where
  /-- The frame. -/
  frame : Frame p lib cell r heap
  /-- Read-only bytes are the same. -/
  same : Frozen p m heap
  /-- The block hash. -/
  hash : Spells (r 2 - 216#64) x.hash.bytes heap
  /-- The strings and the changes. -/
  texts : Texts p H R d ts m heap
  /-- The places of the strings. -/
  slots : ∀ t ∈ ts, Slot r t.at_

variable {p q : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {cell a c b : Word}
  {R gone S : List (Word × Nat)} {d e d' cost : Nat} {ts ts' us vs : List Text} {t : Text}
  {r : Nat → Word} {m heap out : Memory}

/-- The places are on the stack or in the state. -/
theorem Site.slot (site : Site p q lib H P genesis I x cell a c cost r m) (h : Slot r b) :
    Owned p.readable p.writable 8 (b, 32) ∧ H.Owned m b 32 ∧ Apart (deep r) (b, 32) := by
  have stack := site.stack
  have state := site.state.object
  have gap := site.stateGap
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨by region, taken_part site.stackTaken (by region), by region⟩
  · exact ⟨by region, taken_part site.stackTaken (by region), by region⟩
  · exact ⟨by region, site.state.taken.field 8 32 (by decide),
      gap.mono (by region) |>.mono_right (by region)⟩
  · exact ⟨by region, site.state.taken.field 40 32 (by decide),
      gap.mono (by region) |>.mono_right (by region)⟩

/-- Different places are apart. -/
theorem Site.slots (site : Site p q lib H P genesis I x cell a c cost r m) {b b' : Word}
    (h : Slot r b) (h' : Slot r b') (ne : b ≠ b') : Apart (b, 32) (b', 32) := by
  have gap := site.stateGap
  rcases h with rfl | rfl | rfl | rfl <;> rcases h' with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl ne | region

/-- The function has hashed the header. -/
theorem Inside.start (frame : Frame p lib cell r heap) (same : Frozen p m heap)
    (hash : Spells (r 2 - 216#64) x.hash.bytes heap) (since : Since H [] R d m heap) :
    Inside p lib H cell x R d [] r m heap :=
  ⟨frame, same, hash, .start since, by simp⟩

/-- The facts survive a step that keeps the frame and the block hash. The returned blocks are
new. -/
theorem Inside.step (h : Inside p lib H cell x R d ts r m heap)
    (site : Site p q lib H P genesis I x cell a c cost r m) (step : Since H gone S e heap out)
    (same : Frozen p heap out) (new : ∀ q ∈ gone, Unused H m q)
    (gap : ∀ q ∈ S, Apart q (r 2 - 120#64, 120) ∧ Apart q (r 2 - 216#64, 32))
    (texts : Texts p H R d' ts' m out) (slots : ∀ t ∈ ts', Slot r t.at_) :
    Inside p lib H cell x R d' ts' r m out := by
  have taken := h.texts.step.owned site.stackTaken
  have clear (q : Word × Nat) (mem : q ∈ gone) : Apart q (stackOf r) :=
    (new q mem).apart site.stackTaken
  have frame : Copy heap out (r 2 - 120#64) (r 2 - 120#64) 120 := fun _ lt =>
    step.keeps.byte (taken_part taken (by region)) (fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact ((clear q mem).mono_right
          (show Part (r 2 - 120#64, 120) (stackOf r) by region)).reads
      · exact (gap q mem).1.reads) lt
  have hash : Copy heap out (r 2 - 216#64) (r 2 - 216#64) 32 := fun _ lt =>
    step.keeps.byte (taken_part taken (by region)) (fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact ((clear q mem).mono_right
          (show Part (r 2 - 216#64, 32) (stackOf r) by region)).reads
      · exact (gap q mem).2.reads) lt
  have size : x.hash.bytes.length = 32 := x.hash.length_val
  exact ⟨h.frame.copied same frame, h.same.trans same, Spells.copied h.hash (by rwa [size]), texts,
    slots⟩

/-- The part of the stack below the frame may change. -/
private theorem deep_in (all : stackOf r ∈ R) : ∀ q ∈ [deep r], ∃ s ∈ R, Part q s :=
  List.forall_mem_singleton.mpr ⟨_, all, by region⟩

/-- A step that leaves the strings alone. -/
theorem Inside.quiet (h : Inside p lib H cell x R d ts r m heap)
    (site : Site p q lib H P genesis I x cell a c cost r m) (all : stackOf r ∈ R)
    (step : Since H [] [deep r] e heap out) (same : Frozen p heap out) :
    Inside p lib H cell x R (d + e) ts r m out :=
  h.step site step same (by simp) (by simpa using ⟨by region, by region⟩)
    (h.texts.quiet step (deep_in all) fun t mem => List.forall_mem_singleton.mpr
      (site.slot (h.slots t mem)).2.2) h.slots

/-- A step that builds a string on the stack. -/
theorem Inside.push (h : Inside p lib H cell x R d ts r m heap)
    (site : Site p q lib H P genesis I x cell a c cost r m) (all : stackOf r ∈ R)
    (slot : b = r 2 - 184#64 ∨ b = r 2 - 152#64) (free : ∀ t ∈ ts, b ≠ t.at_)
    (step : Since H [] [(b, 32), deep r] e heap out) (same : Frozen p heap out) {n : Nat}
    {bs : List (Word × Nat)} (string : StringAt p H b n bs out)
    (new : ∀ q ∈ bs, Unused H heap q) :
    Inside p lib H cell x R (d + e) (⟨b, n, bs⟩ :: ts) r m out := by
  have mine : Slot r b := by
    rcases slot with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
  have own := site.slot mine
  have part : Part (b, 32) (stackOf r) := by rcases slot with rfl | rfl <;> region
  have gap : Apart (b, 32) (r 2 - 120#64, 120) ∧ Apart (b, 32) (r 2 - 216#64, 32) := by
    rcases slot with rfl | rfl <;> exact ⟨by region, by region⟩
  refine h.step site step same (by simp) (by simpa using ⟨gap, by region, by region⟩)
    (h.texts.push step (List.forall_mem_cons.mpr ⟨⟨_, all, part⟩, deep_in all⟩)
      (fun t mem => List.forall_mem_cons.mpr ⟨site.slots mine (h.slots t mem) (free t mem),
        List.forall_mem_singleton.mpr (site.slot (h.slots t mem)).2.2⟩) string new own.2.1
      fun t mem => site.slots mine (h.slots t mem) (free t mem))
    (List.forall_mem_cons.mpr ⟨mine, h.slots⟩)

/-- A step that returns the block of a string. -/
theorem Inside.pop (h : Inside p lib H cell x R d (us ++ t :: vs) r m heap)
    (site : Site p q lib H P genesis I x cell a c cost r m) (all : stackOf r ∈ R)
    (step : Since H t.blocks [deep r] e heap out) (same : Frozen p heap out) :
    Inside p lib H cell x R (d + e) (us ++ vs) r m out := by
  have sub (u : Text) (mem : u ∈ us ++ vs) : Slot r u.at_ := h.slots u (by
    simp only [List.mem_append, List.mem_cons] at mem ⊢
    tauto)
  exact h.step site step same (h.texts.new t (by simp)) (by simpa using ⟨by region, by region⟩)
    (h.texts.pop step (deep_in all) fun u mem => List.forall_mem_singleton.mpr
      (site.slot (sub u mem)).2.2) sub

/-- A step below the frame keeps the state. -/
theorem Inside.state (h : Inside p lib H cell x R d ts r m heap)
    (site : Site p q lib H P genesis I x cell a c cost r m) (step : Since H gone S e heap out)
    (new : ∀ q ∈ gone, Unused H m q) (gap : ∀ q ∈ S, Part q (stackOf r)) :
    Copy heap out (r 12) (r 12) 72 := fun _ lt =>
  step.keeps.byte (h.texts.step.owned site.state.taken) (fun q mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact ((new q mem).apart site.state.taken).reads
    · exact (site.stateGap.mono (gap q mem)).reads) lt

/-- The state is still fresh if its bytes are the same. -/
theorem Inside.fresh (h : Inside p lib H cell x R d ts r m out)
    (site : Site p q lib H P genesis I x cell a c cost r m) (fresh : FreshState p H (r 12) heap)
    (copy : Copy heap out (r 12) (r 12) 72) : FreshState p H (r 12) out := by
  obtain ⟨object, _, mode, reason, message⟩ := fresh
  exact ⟨object, h.texts.step.owned site.state.taken, by rv_fact, by rv_fact, by rv_fact⟩

/-- More memory may change. -/
theorem Inside.widen (h : Inside p lib H cell x R d ts r m heap)
    (inside : ∀ q ∈ R, ∃ s ∈ S, Part q s) : Inside p lib H cell x S d ts r m heap :=
  ⟨h.frame, h.same, h.hash, { h.texts with step := h.texts.step.parts inside }, h.slots⟩

/-- A larger number of requests. -/
theorem Inside.less (h : Inside p lib H cell x R d ts r m heap) (le : d ≤ e) :
    Inside p lib H cell x R e ts r m heap :=
  ⟨h.frame, h.same, h.hash, { h.texts with step := h.texts.step.less le }, h.slots⟩

/-- The place for arguments and small objects. -/
abbrev spare (r : Nat → Word) : Word × Nat := (r 2 - 544#64, 328)

/-- A step below the frame keeps the small objects. -/
theorem Inside.spareCopy (h : Inside p lib H cell x R d ts r m heap)
    (site : Site p q lib H P genesis I x cell a c cost r m) (step : Since H gone S e heap out)
    (new : ∀ q ∈ gone, Unused H m q) (gap : ∀ q ∈ S, Apart q (spare r)) :
    Copy heap out (spare r).1 (spare r).1 328 := fun _ lt =>
  step.keeps.byte (taken_part (h.texts.step.owned site.stackTaken) (by
    have := site.stack
    change Part (spare r) (stackOf r)
    region)) (fun q mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact (((new q mem).apart site.stackTaken).mono_right (by
        have := site.stack
        change Part (spare r) (stackOf r)
        region)).reads
    · exact (gap q mem).reads) lt

/-- Stores of arguments and small objects. -/
theorem Inside.args (h : Inside p lib H cell x R d ts r m heap)
    (site : Site p q lib H P genesis I x cell a c cost r m) (all : stackOf r ∈ R)
    (stores : Changes [spare r] heap out) :
    Frozen p heap out ∧ Inside p lib H cell x R d ts r m out ∧
      Copy heap out (r 12) (r 12) 72 := by
  have stack := site.stack
  have same : Frozen p heap out := changes_frozen stores (by simpa using by region)
  have step : Since H [] [spare r] 0 heap out := .changes stores (by
    simpa using taken_part (h.texts.step.owned site.stackTaken) (by region))
  refine ⟨same, ?_, h.state site step (by simp) (by simpa using by region)⟩
  refine h.step site step same (by simp) (by simpa using ⟨by region, by region⟩)
    (h.texts.quiet step (List.forall_mem_singleton.mpr ⟨_, all, by region⟩) fun t mem =>
      List.forall_mem_singleton.mpr ?_) h.slots
  rcases h.slots t mem with eq | eq | eq | eq <;> rw [eq]
  · region
  · region
  · exact (site.stateGap.mono (show Part (spare r) (stackOf r) by region)).mono_right (by region)
  · exact (site.stateGap.mono (show Part (spare r) (stackOf r) by region)).mono_right (by region)

/-- The store of the result for the caller. -/
theorem Inside.placed (h : Inside p lib H cell x R d [] r m heap)
    (site : Site p q lib H P genesis I x cell a c cost r m) (some : r 13 ≠ 0#64)
    (mem : (r 13, 8) ∈ R) (stores : Changes [(r 13, 8)] heap out) :
    Frozen p heap out ∧ Inside p lib H cell x R d [] r m out ∧ Copy heap out (r 12) (r 12) 72 := by
  obtain ⟨own, taken, stackGap, stateGap⟩ := site.place some
  have stack := site.stack
  have same : Frozen p heap out := changes_frozen stores (by simpa using by region)
  have step : Since H [] [(r 13, 8)] 0 heap out := .changes stores (by
    simpa using h.texts.step.owned taken)
  have back := stackGap.symm
  refine ⟨same, h.step site step same (by simp) (by
    simpa using ⟨back.mono_right (by region), back.mono_right (by region)⟩)
    (h.texts.quiet step (List.forall_mem_singleton.mpr ⟨_, mem, .refl⟩) (by simp)) h.slots, ?_⟩
  exact step.copy (h.texts.step.owned site.state.taken) (by simpa using stateGap.symm)

/-- The index is the same as long as the changes do not touch it. -/
theorem Inside.index (h : Inside p lib H cell x R d ts r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m)
    (gap : ∀ s ∈ R, ∀ q ∈ I.parts c, Apart s q) : HeaderIndexAt p H c I heap :=
  site.index.since h.texts.step h.same site.host.null gap

/-- The stack below the frame is in use. -/
theorem Inside.under (h : Inside p lib H cell x R d ts r m heap)
    (site : Site p q lib H P genesis I x cell a c cost r m) :
    H.Owned heap (r 2 - 17792#64) 17248 := by
  have stack := site.stack
  exact taken_part (h.texts.step.owned site.stackTaken)
    (show Part (r 2 - 17792#64, 17248) (stackOf r) by region)

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
