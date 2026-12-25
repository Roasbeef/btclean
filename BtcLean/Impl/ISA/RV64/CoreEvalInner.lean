import BtcLean.Impl.ISA.RV64.CoreEvalStorage

/-!
  # Storage calls of functions that a handler calls on RV64

  A function called by a handler has its own frame below the frame of
  EvalScript. Its storage calls start from that lower stack pointer.

  Checked claims:
  * operator new, the sized delete and memmove keep the state of the
    interpreter when a function with stack pointer `E.sp + d` calls them.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell old out a back src d : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n i j room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u : State} {post : State → Prop}

/-- The slot below a stack pointer that a storage function may change. -/
def lowSlot (d : Word) : Word × Nat := (d + 18446744073709547520#64, 4096)

/-- A stack pointer below the frame of EvalScript that leaves room for a
storage call. -/
def Inner (d : Word) : Prop :=
  ((d + 65776#64).toNat % 16 = 0 ∧ 4096 ≤ (d + 65776#64).toNat ∧ (d + 65776#64).toNat ≤ 65776) ∧
    ∀ z ∈ stageSlots, SlotsApart (lowSlot d) z

instance (d : Word) : Decidable (Inner d) := inferInstanceAs (Decidable (_ ∧ _))

/-- The frame of the function. -/
theorem Inner.frame (h : Inner d) (outer : StackFrame S 65776 1744 E.sp) :
    StackFrame S 4096 0 (E.sp + d) := by
  obtain ⟨⟨even, lo, hi⟩, -⟩ := h
  have al := outer.aligned
  have part := outer.slot (d + 18446744073709547520#64) 4096 (by bv_omega)
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_add] at even ⊢
    simp only [BitVec.toNat_ofNat] at even
    omega
  · rwa [BitVec.sub_eq_add_neg, BitVec.add_assoc, show -BitVec.ofNat 64 4096 =
      18446744073709547520#64 by decide]

/-- The stack of the storage function as a slot. -/
theorem low_range : callRange (E.sp + d) = (E.sp + (lowSlot d).1, (lowSlot d).2) := by
  rw [callRange, lowSlot, BitVec.add_assoc]

/-- It lies in the range of EvalScript. -/
theorem Inner.fit (h : Inner d) :
    ∀ o ∈ [lowSlot d], (o.1 + 65776#64).toNat + o.2 ≤ 67520 := by
  obtain ⟨⟨-, lo, hi⟩, -⟩ := h
  refine List.forall_mem_singleton.mpr ?_
  simp only [lowSlot]
  bv_omega

/-- The slots of the state are elsewhere. -/
theorem Inner.gap (h : Inner d) : ∀ o ∈ [lowSlot d], ∀ z ∈ stageSlots, SlotsApart o z :=
  List.forall_mem_singleton.mpr h.2

/-- A request. A large request uses up several units of the room. -/
theorem Stage.createInLarge (inner : Inner d) (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + units j) u.mem n old room last out cap rows temp)
    (call : Calling (E.sp + d) g m (HeapService.new).base back u) (even : back.toNat % 2 = 0)
    (count : u.regs 10 = word j) (pos : 0 < j) (limit : j ≤ largeLimit)
    (next : ∀ v, CallSite (E.sp + d) g back v →
      H.Grant (spots E.sp [lowSlot d]) u.mem v.mem j (v.regs 10) →
      Stage H S base start E mine k v.mem n old room last out cap rows ((v.regs 10, j) :: temp) →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨news, trail, own⟩ := h.trail
  have low := E.slots inner.fit
  have range : [callRange (E.sp + d)] = spots E.sp [lowSlot d] := by rw [low_range]; rfl
  refine createGrantedLarge fixed.ses (inner.frame fixed.frame) (by decide) call even h.work
    trail ⟨E.range, List.mem_cons_self, low _ (range ▸ List.mem_singleton_self _)⟩ count pos limit
    fun v site effect work trail => next v site (range ▸ effect) ?_
  have keep := effect.keeps
  rw [range] at keep
  have away (r : Word × Nat) (mem : r ∈ spots E.sp [lowSlot d]) :=
    h.away ((low r mem).trans fixed.frame.inside)
  refine h.after fixed keep (spots_apart inner.gap) (fun r mem => fixed.apart.mono (low r mem))
    (fun r mem => (away r mem).1) (fun r mem b mem' => (away r mem).2 b (mem_stageBlocks mem'))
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

/-- A request. -/
theorem Stage.createIn (inner : Inner d) (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap rows temp)
    (call : Calling (E.sp + d) g m (HeapService.new).base back u) (even : back.toNat % 2 = 0)
    (count : u.regs 10 = word j) (pos : 0 < j) (limit : j ≤ heapLimit)
    (next : ∀ v, CallSite (E.sp + d) g back v →
      H.Grant (spots E.sp [lowSlot d]) u.mem v.mem j (v.regs 10) →
      Stage H S base start E mine k v.mem n old room last out cap rows ((v.regs 10, j) :: temp) →
      Served p lib post v) : Served p lib post u :=
  Stage.createInLarge inner fixed (by rw [units_one limit]; exact h) call even count pos
    (limit.trans (by decide)) next

/-- The sized delete of a temporary block. -/
theorem Stage.destroyIn (inner : Inner d) (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows ((a, j) :: temp))
    (call : Calling (E.sp + d) g m (HeapService.delete).base back u)
    (even : back.toNat % 2 = 0) (block : u.regs 10 = a)
    (count : u.regs 11 = word j) (short : j < 2 ^ 64)
    (next : ∀ v, CallSite (E.sp + d) g back v →
      H.Keeps ((a, j) :: spots E.sp [lowSlot d]) u.mem v.mem →
      Stage H S base start E mine k v.mem n old room last out cap rows temp →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨news, trail, own⟩ := h.trail
  have low := E.slots inner.fit
  have range : [callRange (E.sp + d)] = spots E.sp [lowSlot d] := by rw [low_range]; rfl
  have order : (stageBlocks old room out cap rows ((a, j) :: temp) ++ mine).Perm
      ((a, j) :: (stageBlocks old room out cap rows temp ++ mine)) := by
    have := List.perm_middle (a := (a, j)) (l₁ := scriptBlocks old room ++
      stackBlocks out cap rows) (l₂ := temp ++ mine)
    simpa only [stageBlocks, List.append_assoc, List.cons_append] using this
  have work := h.work.perm order
  have named : (a, j) ∈ stageBlocks old room out cap rows ((a, j) :: temp) := by simp [stageBlocks]
  refine destroyBlock fixed.ses (inner.frame fixed.frame) (by decide) call even work
    short trail ⟨E.range, List.mem_cons_self, low _ (range ▸ List.mem_singleton_self _)⟩
    ⟨_, List.mem_append_right _ (own _ named), .refl⟩ block count
    fun v site keep work' trail => next v site (range ▸ keep) ?_
  replace keep : H.Keeps ((a, j) :: spots E.sp [lowSlot d]) u.mem v.mem := range ▸ keep
  have away (r : Word × Nat) (mem : r ∈ spots E.sp [lowSlot d]) :=
    h.away ((low r mem).trans fixed.frame.inside)
  have apart := (List.pairwise_cons.mp work.apart).1
  have outer : Apart (a, j) S := work.away _ List.mem_cons_self
  refine h.after fixed keep (List.forall_mem_cons.mpr ⟨fun z mem => outer.mono_right
      ((E.slots stageSlots_fit z mem).trans fixed.frame.inside), spots_apart inner.gap⟩)
    (List.forall_mem_cons.mpr ⟨outer.mono_right fixed.inside,
      fun r mem => fixed.apart.mono (low r mem)⟩)
    (List.forall_mem_cons.mpr ⟨h.stack.apartFront fun b mem => apart b (by simp [stageBlocks, mem]),
      fun r mem => (away r mem).1⟩)
    (List.forall_mem_cons.mpr ⟨fun b mem => apart b (List.mem_append_left _ (mem_stageBlocks mem)),
      fun r mem b mem' => (away r mem).2 b (mem_stageBlocks mem')⟩)
    work' ⟨_, trail, fun b mem => own b ?_⟩
  simp only [stageBlocks, List.mem_append, List.mem_cons] at mem ⊢
  exact mem.imp_right (Or.imp_right Or.inr)

/-- memmove fills the first bytes of a temporary block. -/
theorem Stage.copyIn (inner : Inner d) (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows ((a, j) :: temp))
    (call : Calling (E.sp + d) g m (HeapService.move).base back u)
    (even : back.toNat % 2 = 0) (short : i < 2 ^ 64) (le : i ≤ j)
    (dst : u.regs 10 = a) (from_ : u.regs 11 = src) (count : u.regs 12 = word i)
    (read : Span p.readable src i) (away : Apart S (src, i))
    (next : ∀ v, CallSite (E.sp + d) g back v → v.regs 10 = a →
      Changes ((a, i) :: spots E.sp [lowSlot d]) u.mem v.mem →
      ShaReply.argument v.mem a (word i) = ShaReply.argument u.mem src (word i) →
      Stage H S base start E mine k v.mem n old room last out cap rows ((a, j) :: temp) →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨news, trail, own⟩ := h.trail
  have range : [callRange (E.sp + d)] = spots E.sp [lowSlot d] := by rw [low_range]; rfl
  have low : Part (callRange (E.sp + d)) E.range :=
    E.slots inner.fit _ (range ▸ List.mem_singleton_self _)
  have named : (a, j) ∈ stageBlocks old room out cap rows ((a, j) :: temp) := by simp [stageBlocks]
  have lowS := low.trans fixed.frame.inside
  refine transfer fixed.ses (inner.frame fixed.frame) (by decide) call even (.inl rfl) h.work trail
    ⟨E.range, List.mem_cons_self, low⟩ dst from_ count short read (away.mono lowS)
    ⟨(a, j), List.mem_cons_of_mem _ (List.mem_append_left _ named), Part.head le⟩
    (((h.away lowS).2 _ named).mono_right (Part.head le))
    ⟨_, List.mem_append_right _ (own _ named), Part.head le⟩
    fun v site keep same result _ _ => ?_
  replace keep : Changes ((a, i) :: spots E.sp [lowSlot d]) u.mem v.mem := range ▸ keep
  exact next v site result keep (moved_argument short same) (h.fill (os := [lowSlot d]) fixed
    (keep.parts (List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self, Part.head le⟩,
      fun r mem => ⟨r, List.mem_cons_of_mem _ mem, .refl⟩⟩)) inner.gap inner.fit)

end BtcLean.Impl.ISA.RV64.CoreEval
