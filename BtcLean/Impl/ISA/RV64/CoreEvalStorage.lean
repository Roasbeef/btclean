import BtcLean.Impl.ISA.RV64.CoreEvalSite
import BtcLean.Impl.ISA.RV64.CoreGrantStorage
import BtcLean.Impl.ISA.RV64.CoreTransfer

/-!
  # Storage calls from the body of EvalScript on RV64

  The handlers request, fill and release temporary blocks. These rules
  carry the whole state of the interpreter through such a call.

  Checked claims:
  * A request adds one temporary block and a release removes one.
  * Filling a temporary block changes only its contents.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out a back src : Word} {E : EvalCall}
  {mine temp os : List (Word × Nat)} {k n j room cap : Nat} {last bytes : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u : State} {post : State → Prop}

/-- The stack below the body as a slot. -/
private theorem low : callRange E.sp = (E.sp + 18446744073709547520#64, 4096) := rfl

/-- The slots of the state and the header of the stack miss the stack below the body. -/
private theorem low_gap : ∀ o ∈ [((18446744073709547520#64 : Word), 4096)], ∀ z ∈ stageSlots,
    SlotsApart o z := by decide

/-- A request from the body, with all facts about the new block. A large
request uses up several units of the room. -/
theorem Stage.askLarge (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + units j) u.mem n old room last out cap rows temp)
    (call : Calling E.sp g m (HeapService.new).base back u)
    (even : back.toNat % 2 = 0) (count : u.regs 10 = word j) (pos : 0 < j) (limit : j ≤ largeLimit)
    (next : ∀ v, CallSite E.sp g back v →
      H.Grant [callRange E.sp] u.mem v.mem j (v.regs 10) →
      Stage H S base start E mine k v.mem n old room last out cap rows ((v.regs 10, j) :: temp) →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨news, trail, own⟩ := h.trail
  refine createGrantedLarge fixed.ses fixed.frame (by decide) call even h.work trail
    ⟨E.range, List.mem_cons_self, E.slot _ _ (by decide)⟩ count pos limit
    fun v site effect work trail => next v site effect ?_
  have away := h.away (fixed.frame.slot 18446744073709547520#64 4096 (by decide))
  refine h.after fixed effect.keeps (spots_apart (os := [(18446744073709547520#64, 4096)]) low_gap)
    (List.forall_mem_singleton.mpr (fixed.apart.mono (E.slot _ _ (by decide))))
    (List.forall_mem_singleton.mpr away.1)
    (List.forall_mem_singleton.mpr fun b mem => away.2 b (mem_stageBlocks mem))
    (work.perm ?_) ⟨_, trail, fun b mem => ?_⟩
  · have := List.perm_middle (a := (v.regs 10, j)) (l₁ := scriptBlocks old room ++
      stackBlocks out cap rows) (l₂ := temp ++ mine)
    simpa only [stageBlocks, List.append_assoc, List.cons_append] using this.symm
  · simp only [stageBlocks, List.mem_append, List.mem_cons] at mem own ⊢
    rcases mem with mem | mem | mem | mem
    · exact .inr (own b (.inl mem))
    · exact .inr (own b (.inr (.inl mem)))
    · exact .inl mem
    · exact .inr (own b (.inr (.inr mem)))

/-- A request from the body, with all facts about the new block. -/
theorem Stage.ask (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap rows temp)
    (call : Calling E.sp g m (HeapService.new).base back u)
    (even : back.toNat % 2 = 0) (count : u.regs 10 = word j) (pos : 0 < j) (limit : j ≤ heapLimit)
    (next : ∀ v, CallSite E.sp g back v →
      H.Grant [callRange E.sp] u.mem v.mem j (v.regs 10) →
      Stage H S base start E mine k v.mem n old room last out cap rows ((v.regs 10, j) :: temp) →
      Served p lib post v) : Served p lib post u :=
  Stage.askLarge fixed (by rw [units_one limit]; exact h) call even count pos
    (limit.trans (by decide)) next

/-- A request from the body. A large request uses up several units of the
room. -/
theorem Stage.createLarge (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + units j) u.mem n old room last out cap rows temp)
    (call : Calling E.sp g m (HeapService.new).base back u)
    (even : back.toNat % 2 = 0) (count : u.regs 10 = word j) (pos : 0 < j) (limit : j ≤ largeLimit)
    (next : ∀ v, CallSite E.sp g back v → v.regs 10 ≠ 0 →
      H.Keeps [callRange E.sp] u.mem v.mem →
      Stage H S base start E mine k v.mem n old room last out cap rows ((v.regs 10, j) :: temp) →
      Served p lib post v) : Served p lib post u :=
  h.askLarge fixed call even count pos limit fun v site effect =>
    next v site effect.nonzero effect.keeps

/-- A request from the body. -/
theorem Stage.create (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap rows temp)
    (call : Calling E.sp g m (HeapService.new).base back u)
    (even : back.toNat % 2 = 0) (count : u.regs 10 = word j) (pos : 0 < j) (limit : j ≤ heapLimit)
    (next : ∀ v, CallSite E.sp g back v → v.regs 10 ≠ 0 →
      H.Keeps [callRange E.sp] u.mem v.mem →
      Stage H S base start E mine k v.mem n old room last out cap rows ((v.regs 10, j) :: temp) →
      Served p lib post v) : Served p lib post u :=
  Stage.createLarge fixed (by rw [units_one limit]; exact h) call even count pos
    (limit.trans (by decide)) next

/-- The sized delete from the body. -/
theorem Stage.destroy (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows ((a, j) :: temp))
    (call : Calling E.sp g m (HeapService.delete).base back u)
    (even : back.toNat % 2 = 0) (block : u.regs 10 = a) (count : u.regs 11 = word j)
    (short : j < 2 ^ 64)
    (next : ∀ v, CallSite E.sp g back v →
      H.Keeps [(a, j), callRange E.sp] u.mem v.mem →
      Stage H S base start E mine k v.mem n old room last out cap rows temp →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨news, trail, own⟩ := h.trail
  have order : (stageBlocks old room out cap rows ((a, j) :: temp) ++ mine).Perm
      ((a, j) :: (stageBlocks old room out cap rows temp ++ mine)) := by
    have := List.perm_middle (a := (a, j)) (l₁ := scriptBlocks old room ++
      stackBlocks out cap rows) (l₂ := temp ++ mine)
    simpa only [stageBlocks, List.append_assoc, List.cons_append] using this
  have work := h.work.perm order
  have named : (a, j) ∈ stageBlocks old room out cap rows ((a, j) :: temp) := by simp [stageBlocks]
  refine destroyBlock fixed.ses fixed.frame (by decide) call even work short trail
    ⟨E.range, List.mem_cons_self, E.slot _ _ (by decide)⟩
    ⟨_, List.mem_append_right _ (own _ named), .refl⟩ block count
    fun v site keep work' trail => next v site keep ?_
  have away := h.away (fixed.frame.slot 18446744073709547520#64 4096 (by decide))
  have apart := (List.pairwise_cons.mp work.apart).1
  have outer : Apart (a, j) S := work.away _ List.mem_cons_self
  refine h.after fixed keep (List.forall_mem_cons.mpr ⟨fun z mem => outer.mono_right
      ((E.slots stageSlots_fit z mem).trans fixed.frame.inside),
      spots_apart (os := [(18446744073709547520#64, 4096)]) low_gap⟩)
    (List.forall_mem_cons.mpr ⟨outer.mono_right fixed.inside,
      List.forall_mem_singleton.mpr (fixed.apart.mono (E.slot _ _ (by decide)))⟩)
    (List.forall_mem_cons.mpr ⟨h.stack.apartFront fun b mem => apart b (by simp [stageBlocks, mem]),
      List.forall_mem_singleton.mpr away.1⟩)
    (List.forall_mem_cons.mpr ⟨fun b mem => apart b (List.mem_append_left _ (mem_stageBlocks mem)),
      List.forall_mem_singleton.mpr fun b mem => away.2 b (mem_stageBlocks mem)⟩)
    work' ⟨_, trail, fun b mem => own b ?_⟩
  simp only [stageBlocks, List.mem_append, List.mem_cons] at mem ⊢
  exact mem.imp_right (Or.imp_right Or.inr)

/-- A change inside a temporary block keeps the state. -/
theorem Stage.fill (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows ((a, j) :: temp))
    (keep : Changes ((a, j) :: spots E.sp os) m heap)
    (gap : ∀ o ∈ os, ∀ z ∈ stageSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65776#64).toNat + o.2 ≤ 67520) :
    Stage H S base start E mine k heap n old room last out cap rows ((a, j) :: temp) := by
  have order : (stageBlocks old room out cap rows ((a, j) :: temp) ++ mine).Perm
      ((a, j) :: (stageBlocks old room out cap rows temp ++ mine)) := by
    have := List.perm_middle (a := (a, j)) (l₁ := scriptBlocks old room ++
      stackBlocks out cap rows) (l₂ := temp ++ mine)
    simpa only [stageBlocks, List.append_assoc, List.cons_append] using this
  have work := h.work.perm order
  have named : (a, j) ∈ stageBlocks old room out cap rows ((a, j) :: temp) := by simp [stageBlocks]
  have away (r : Word × Nat) (mem : r ∈ spots E.sp os) :=
    h.away ((E.slots fit r mem).trans fixed.frame.inside)
  have apart := (List.pairwise_cons.mp work.apart).1
  have outer : Apart (a, j) S := work.away _ List.mem_cons_self
  have inside : ∀ r ∈ (a, j) :: spots E.sp os, ∃ q ∈ S ::
      (stageBlocks old room out cap rows ((a, j) :: temp) ++ mine), Part r q :=
    List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ named), .refl⟩,
      fun r mem => ⟨S, List.mem_cons_self, (E.slots fit r mem).trans fixed.frame.inside⟩⟩
  exact h.next fixed (.changes keep fun r mem => h.work.owned (inside r mem))
    (List.forall_mem_cons.mpr ⟨fun z mem => outer.mono_right
      ((E.slots stageSlots_fit z mem).trans fixed.frame.inside), spots_apart gap⟩)
    (List.forall_mem_cons.mpr ⟨outer.mono_right fixed.inside,
      fun r mem => fixed.apart.mono (E.slots fit r mem)⟩)
    (List.forall_mem_cons.mpr ⟨h.stack.apartFront fun b mem => apart b (by simp [stageBlocks, mem]),
      fun r mem => (away r mem).1⟩)
    (List.forall_mem_cons.mpr ⟨fun b mem => apart b (List.mem_append_left _ (mem_stageBlocks mem)),
      fun r mem b mem' => (away r mem).2 b (mem_stageBlocks mem')⟩)
    (List.forall_mem_cons.mpr ⟨⟨_, List.mem_append_right _ named, .refl⟩,
      fun r mem => ⟨E.range, List.mem_append_left _ List.mem_cons_self, E.slots fit r mem⟩⟩)
    (h.work.changes keep inside)

/-- memmove from the body fills a temporary block. -/
theorem Stage.copy (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows ((a, j) :: temp))
    (call : Calling E.sp g m (HeapService.move).base back u)
    (even : back.toNat % 2 = 0) (short : j < 2 ^ 64) (dst : u.regs 10 = a) (from_ : u.regs 11 = src)
    (count : u.regs 12 = word j) (read : Span p.readable src j) (away : Apart S (src, j))
    (next : ∀ v, CallSite E.sp g back v → v.regs 10 = a →
      Changes ((a, j) :: spots E.sp [(18446744073709547520#64, 4096)]) u.mem v.mem →
      ShaReply.argument v.mem a (word j) = ShaReply.argument u.mem src (word j) →
      Stage H S base start E mine k v.mem n old room last out cap rows ((a, j) :: temp) →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨news, trail, own⟩ := h.trail
  have named : (a, j) ∈ stageBlocks old room out cap rows ((a, j) :: temp) := by simp [stageBlocks]
  have low : Part (callRange E.sp) S := fixed.frame.slot 18446744073709547520#64 4096 (by decide)
  exact transfer fixed.ses fixed.frame (by decide) call even (.inl rfl) h.work trail
    ⟨E.range, List.mem_cons_self, E.slot _ _ (by decide)⟩ dst from_ count short read
    (away.mono low) ⟨(a, j), List.mem_cons_of_mem _ (List.mem_append_left _ named), .refl⟩
    ((h.away low).2 _ named) ⟨_, List.mem_append_right _ (own _ named), .refl⟩
    fun v site keep same result _ _ => next v site result keep (moved_argument short same)
      (h.fill (os := [(18446744073709547520#64, 4096)]) fixed keep low_gap (by decide))

end BtcLean.Impl.ISA.RV64.CoreEval
