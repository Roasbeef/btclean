import BtcLean.Impl.ISA.RV64.Chain.ByteVector
import BtcLean.Impl.ISA.RV64.Chain.Texts
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Frame
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Site
import BtcLean.Impl.ISA.X86.Chain.Objects

/-!
  # The memory inside `AcceptBlockHeader` of Core on x86-64

  The frame has room for the block hash and for two strings. The two strings of the state
  exist after a rejection.

  Checked claims:
  * `Inside.start`: the facts hold when the block hash is on the stack.
  * `Inside.step`: they survive a step that keeps the frame and the block hash.
  * `Inside.quiet`, `Inside.push`, `Inside.pop`: a step that leaves the strings alone, a step
    that builds a string and a step that returns one.
  * `Inside.state`, `Inside.locals`: a step below the frame keeps the state and the local
    variables.
  * `Inside.fresh`: a fresh state is still fresh if its bytes are the same.
  * `Inside.widen`, `Inside.less`: the facts allow more changes and more requests.
  * `Inside.stored`, `Inside.placed`: the store of a local variable and the store of the result
    for the caller.
  * `Inside.index`: the index is the same.
  * `Inside.under`: the stack below the frame is in use.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (FreshState HeaderIndex HeaderIndexAt Since Spells StringAt Text
  Texts Unused changes_frozen taken_part)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A string of the function is in one of these places. -/
def Slot (r : Nat → Word) (a : Word) : Prop :=
  a = r 4 - 104#64 ∨ a = r 4 - 136#64 ∨ a = r 2 + 8#64 ∨ a = r 2 + 40#64

/-- The stack below the frame. -/
abbrev deep (r : Nat → Word) : Word × Nat := (r 4 - 16656#64, 16424)

/-- The function has the block hash of `x` and the strings `ts`. Since the memory `m` at the
start only the ranges `R` and new blocks have changed. -/
structure Inside (p : Permissions) (H : Heap (UserData p)) (fs : Word)
    (x : BlockHeader) (R : List (Word × Nat)) (d : Nat) (ts : List Text) (r : Nat → Word)
    (m heap : Memory) : Prop where
  /-- The frame. -/
  frame : Frame p fs r m heap
  /-- Read-only bytes are the same. -/
  same : Frozen (user p) m heap
  /-- The block hash. -/
  hash : Spells (r 4 - 168#64) x.hash.bytes heap
  /-- The strings and the changes. -/
  texts : Texts (user p) H R d ts m heap
  /-- The places of the strings. -/
  slots : ∀ t ∈ ts, Slot r t.at_

variable {p q : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {fs a c b : Word}
  {R gone S : List (Word × Nat)} {d e d' cost : Nat} {ts ts' us vs : List Text} {t : Text}
  {r : Nat → Word} {m heap out : Memory}

/-- The places are on the stack or in the state. -/
theorem Site.slot (site : Site p q lib H P genesis I x fs a c cost r m) (h : Slot r b) :
    Owned (reads p) (writes p) 8 (b, 32) ∧ H.Owned m b 32 ∧ Apart (deep r) (b, 32) := by
  have stack := site.stack
  have state : Owned (reads p) (writes p) 8 (r 2, 72) := site.state.object
  have gap := site.stateGap
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨by region, taken_part site.stackTaken (by region), by region⟩
  · exact ⟨by region, taken_part site.stackTaken (by region), by region⟩
  · exact ⟨by region, site.state.taken.field 8 32 (by decide),
      gap.mono (by region) |>.mono_right (by region)⟩
  · exact ⟨by region, site.state.taken.field 40 32 (by decide),
      gap.mono (by region) |>.mono_right (by region)⟩

/-- Different places are apart. -/
theorem Site.slots (site : Site p q lib H P genesis I x fs a c cost r m) {b b' : Word}
    (h : Slot r b) (h' : Slot r b') (ne : b ≠ b') : Apart (b, 32) (b', 32) := by
  have gap := site.stateGap
  rcases h with rfl | rfl | rfl | rfl <;> rcases h' with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl ne | region

/-- The function has hashed the header. -/
theorem Inside.start (frame : Frame p fs r m heap) (same : Frozen (user p) m heap)
    (hash : Spells (r 4 - 168#64) x.hash.bytes heap) (since : Since H [] R d m heap) :
    Inside p H fs x R d [] r m heap :=
  ⟨frame, same, hash, .start since, by simp⟩

/-- Bytes of the frame survive a step elsewhere. The returned blocks are new. -/
theorem Inside.keep (h : Inside p H fs x R d ts r m heap)
    (site : Site p q lib H P genesis I x fs a c cost r m) (step : Since H gone S e heap out)
    (new : ∀ q ∈ gone, Unused H m q) {b : Word} {k : Nat} (part : Part (b, k) (wholeOf r))
    (gap : ∀ q ∈ S, Apart q (b, k)) : Copy heap out b b k := fun _ lt =>
  step.keeps.byte (taken_part (h.texts.step.owned site.stackTaken) part) (fun q mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact (((new q mem).apart site.stackTaken).mono_right part).reads
    · exact (gap q mem).reads) lt

/-- The facts survive a step that keeps the frame and the block hash. The returned blocks are
new. -/
theorem Inside.step (h : Inside p H fs x R d ts r m heap)
    (site : Site p q lib H P genesis I x fs a c cost r m) (step : Since H gone S e heap out)
    (same : Frozen (user p) heap out) (new : ∀ q ∈ gone, Unused H m q)
    (gap : ∀ q ∈ S, Apart q (r 4 - 64#64, 72) ∧ Apart q (r 4 - 168#64, 32))
    (texts : Texts (user p) H R d' ts' m out) (slots : ∀ t ∈ ts', Slot r t.at_) :
    Inside p H fs x R d' ts' r m out := by
  have frame := h.keep site step new (b := r 4 - 64#64) (k := 72) (by region)
    fun q mem => (gap q mem).1
  have hash := h.keep site step new (b := r 4 - 168#64) (k := 32) (by region)
    fun q mem => (gap q mem).2
  have size : x.hash.bytes.length = 32 := x.hash.length_val
  exact ⟨h.frame.copied site.host same frame, h.same.trans same,
    Spells.copied h.hash (by rwa [size]), texts, slots⟩

/-- The part of the stack below the frame may change. -/
private theorem deep_in (all : stackOf r ∈ R) : ∀ q ∈ [deep r], ∃ s ∈ R, Part q s :=
  List.forall_mem_singleton.mpr ⟨_, all, by region⟩

/-- A step that leaves the strings alone. -/
theorem Inside.quiet (h : Inside p H fs x R d ts r m heap)
    (site : Site p q lib H P genesis I x fs a c cost r m) (all : stackOf r ∈ R)
    (step : Since H [] [deep r] e heap out) (same : Frozen (user p) heap out) :
    Inside p H fs x R (d + e) ts r m out :=
  h.step site step same (by simp) (by simpa using ⟨by region, by region⟩)
    (h.texts.quiet step (deep_in all) fun t mem => List.forall_mem_singleton.mpr
      (site.slot (h.slots t mem)).2.2) h.slots

/-- A step that builds a string on the stack. -/
theorem Inside.push (h : Inside p H fs x R d ts r m heap)
    (site : Site p q lib H P genesis I x fs a c cost r m) (all : stackOf r ∈ R)
    (slot : b = r 4 - 104#64 ∨ b = r 4 - 136#64) (free : ∀ t ∈ ts, b ≠ t.at_)
    (step : Since H [] [(b, 32), deep r] e heap out) (same : Frozen (user p) heap out) {n : Nat}
    {bs : List (Word × Nat)} (string : StringAt (user p) H b n bs out)
    (new : ∀ q ∈ bs, Unused H heap q) :
    Inside p H fs x R (d + e) (⟨b, n, bs⟩ :: ts) r m out := by
  have mine : Slot r b := by
    rcases slot with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
  have own := site.slot mine
  have part : Part (b, 32) (stackOf r) := by rcases slot with rfl | rfl <;> region
  have gap : Apart (b, 32) (r 4 - 64#64, 72) ∧ Apart (b, 32) (r 4 - 168#64, 32) := by
    rcases slot with rfl | rfl <;> exact ⟨by region, by region⟩
  refine h.step site step same (by simp) (by simpa using ⟨gap, by region, by region⟩)
    (h.texts.push step (List.forall_mem_cons.mpr ⟨⟨_, all, part⟩, deep_in all⟩)
      (fun t mem => List.forall_mem_cons.mpr ⟨site.slots mine (h.slots t mem) (free t mem),
        List.forall_mem_singleton.mpr (site.slot (h.slots t mem)).2.2⟩) string new own.2.1
      fun t mem => site.slots mine (h.slots t mem) (free t mem))
    (List.forall_mem_cons.mpr ⟨mine, h.slots⟩)

/-- A step that returns the block of a string. -/
theorem Inside.pop (h : Inside p H fs x R d (us ++ t :: vs) r m heap)
    (site : Site p q lib H P genesis I x fs a c cost r m) (all : stackOf r ∈ R)
    (step : Since H t.blocks [deep r] e heap out) (same : Frozen (user p) heap out) :
    Inside p H fs x R (d + e) (us ++ vs) r m out := by
  have sub (u : Text) (mem : u ∈ us ++ vs) : Slot r u.at_ := h.slots u (by
    simp only [List.mem_append, List.mem_cons] at mem ⊢
    tauto)
  exact h.step site step same (h.texts.new t (by simp)) (by simpa using ⟨by region, by region⟩)
    (h.texts.pop step (deep_in all) fun u mem => List.forall_mem_singleton.mpr
      (site.slot (sub u mem)).2.2) sub

/-- A step on the stack keeps the state. -/
theorem Inside.state (h : Inside p H fs x R d ts r m heap)
    (site : Site p q lib H P genesis I x fs a c cost r m) (step : Since H gone S e heap out)
    (new : ∀ q ∈ gone, Unused H m q) (gap : ∀ q ∈ S, Part q (stackOf r)) :
    Copy heap out (r 2) (r 2) 72 := fun _ lt =>
  step.keeps.byte (h.texts.step.owned site.state.taken) (fun q mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact ((new q mem).apart site.state.taken).reads
    · exact (site.stateGap.mono ((gap q mem).trans (.head (by decide)))).reads) lt

/-- A step apart from the local variables keeps them. -/
theorem Inside.locals (h : Inside p H fs x R d ts r m heap)
    (site : Site p q lib H P genesis I x fs a c cost r m) (step : Since H gone S e heap out)
    (new : ∀ q ∈ gone, Unused H m q) (gap : ∀ q ∈ S, Apart q (r 4 - 232#64, 64)) :
    Copy heap out (r 4 - 232#64) (r 4 - 232#64) 64 :=
  h.keep site step new (by region) gap

/-- The state is still fresh if its bytes are the same. -/
theorem Inside.fresh (h : Inside p H fs x R d ts r m out)
    (site : Site p q lib H P genesis I x fs a c cost r m) (fresh : FreshState (user p) H (r 2) heap)
    (copy : Copy heap out (r 2) (r 2) 72) : FreshState (user p) H (r 2) out := by
  obtain ⟨object, _, mode, reason, message⟩ := fresh
  exact ⟨object, h.texts.step.owned site.state.taken, by x_fact, by x_fact, by x_fact⟩

/-- More memory may change. -/
theorem Inside.widen (h : Inside p H fs x R d ts r m heap)
    (inside : ∀ q ∈ R, ∃ s ∈ S, Part q s) : Inside p H fs x S d ts r m heap :=
  ⟨h.frame, h.same, h.hash, { h.texts with step := h.texts.step.parts inside }, h.slots⟩

/-- A larger number of requests. -/
theorem Inside.less (h : Inside p H fs x R d ts r m heap) (le : d ≤ e) :
    Inside p H fs x R e ts r m heap :=
  ⟨h.frame, h.same, h.hash, { h.texts with step := h.texts.step.less le }, h.slots⟩

/-- Stores of local variables. -/
theorem Inside.stored (h : Inside p H fs x R d ts r m heap)
    (site : Site p q lib H P genesis I x fs a c cost r m) (all : stackOf r ∈ R)
    (stores : Changes [(r 4 - 232#64, 64)] heap out) :
    Frozen (user p) heap out ∧ Inside p H fs x R d ts r m out ∧ Copy heap out (r 2) (r 2) 72 := by
  have stack := site.stack
  have part : Part (r 4 - 232#64, 64) (stackOf r) := by region
  have same : Frozen (user p) heap out := changes_frozen stores (by simpa using by region)
  have step : Since H [] [(r 4 - 232#64, 64)] 0 heap out := .changes stores (by
    simpa using taken_part (h.texts.step.owned site.stackTaken) (by region))
  have gap := site.stateGap.mono (part.trans (.head (by decide)))
  refine ⟨same, h.step site step same (by simp) (by simpa using ⟨by region, by region⟩)
    (h.texts.quiet step (List.forall_mem_singleton.mpr ⟨_, all, part⟩) fun t mem =>
      List.forall_mem_singleton.mpr ?_) h.slots, h.state site step (by simp) (by simpa using part)⟩
  rcases h.slots t mem with eq | eq | eq | eq <;> rw [eq]
  · region
  · region
  · exact gap.mono_right (by region)
  · exact gap.mono_right (by region)

/-- The store of the result for the caller. -/
theorem Inside.placed (h : Inside p H fs x R d [] r m heap)
    (site : Site p q lib H P genesis I x fs a c cost r m) (some : r 1 ≠ 0#64) (mem : (r 1, 8) ∈ R)
    (stores : Changes [(r 1, 8)] heap out) :
    Frozen (user p) heap out ∧ Inside p H fs x R d [] r m out ∧ Copy heap out (r 2) (r 2) 72 ∧
      Copy heap out (r 4 - 232#64) (r 4 - 232#64) 64 := by
  obtain ⟨own, taken, stackGap, stateGap⟩ := site.place some
  have stack := site.stack
  have same : Frozen (user p) heap out := changes_frozen stores (by simpa using by region)
  have step : Since H [] [(r 1, 8)] 0 heap out := .changes stores (by
    simpa using h.texts.step.owned taken)
  have back := stackGap.symm
  refine ⟨same, h.step site step same (by simp) (by
    simpa using ⟨back.mono_right (by region), back.mono_right (by region)⟩)
    (h.texts.quiet step (List.forall_mem_singleton.mpr ⟨_, mem, .refl⟩) (by simp)) h.slots,
    step.copy (h.texts.step.owned site.state.taken) (by simpa using stateGap.symm),
    h.locals site step (by simp) (by simpa using back.mono_right (by region))⟩

/-- The index is the same as long as the changes do not touch it. -/
theorem Inside.index (h : Inside p H fs x R d ts r m heap)
    (site : Site p (user p) lib H P genesis I x fs a c cost r m)
    (gap : ∀ s ∈ R, ∀ q ∈ I.parts c, Apart s q) : HeaderIndexAt (user p) H c I heap :=
  site.index.since h.texts.step h.same (fun zero => site.host.null zero.2) gap

/-- The stack below the frame is in use. -/
theorem Inside.under (h : Inside p H fs x R d ts r m heap)
    (site : Site p q lib H P genesis I x fs a c cost r m) :
    H.Owned heap (r 4 - 17448#64) 17216 := by
  have stack := site.stack
  exact taken_part (h.texts.step.owned site.stackTaken)
    (show Part (r 4 - 17448#64, 17216) (wholeOf r) by region)

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
