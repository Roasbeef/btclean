import BtcLean.Impl.ISA.X86.InterpreterPlaces

/-!
  # Storage calls from a helper on x86-64

  A helper of the interpreter has its own frame below that of the handler.
  When it calls a storage function, the stack pointer is 96 bytes lower.

  Checked claims:
  * The state of the handler does not depend on the memory below its frame.
  * A request adds a block without an owner, and memmove fills it.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out back t src : Word} {E : EvalCall}
  {mine more rs : List (Word × Nat)} {k n i j room cap : Nat}
  {last : List UInt8} {rows : List StackRow} {vs : List Spare}
  {g : Nat → Word} {u : State} {post : State → Prop}

/-- The memory below the handler's frame, for the helper and its calls. -/
def lowSlots : List (Word × Nat) := [(18446744073709547416#64, 4200)]

/-- It is on the shared stack. -/
theorem low_fit : ∀ o ∈ lowSlots, (o.1 + 65760#64).toNat + o.2 ≤ 67616 := by decide

/-- The local variables are not there. -/
theorem low_state : ∀ o ∈ lowSlots, ∀ z ∈ stageSlots, SlotsApart o z := by decide

/-- The vectors are not there. -/
theorem low_spare : ∀ o ∈ lowSlots, ∀ z ∈ spareSlots, SlotsApart o z := by decide

/-- Changes below the frame keep the state. -/
theorem Loaded.below (h : Loaded H S base start E mine k m n old room last out cap rows vs more)
    (fixed : EvalFixed p H lib S base start fs E) (keep : Changes (spots E.sp lowSlots) m heap) :
    Loaded H S base start E mine k heap n old room last out cap rows vs more :=
  h.changes fixed keep rfl (fun o mem z own => low_spare o mem z (by
    obtain ⟨v, own', rfl⟩ := List.mem_map.mp own
    exact h.slots v own')) low_state low_fit

/-- So do changes in the free slot after the top. -/
theorem Loaded.belowPlaced
    (h : Loaded H S base start E mine k m n old room last out cap rows vs more)
    (fixed : EvalFixed p H lib S base start fs E) (some : rows.length < cap)
    (keep : Changes ((nextPlace out rows, 24) :: spots E.sp lowSlots) m heap) :
    Loaded H S base start E mine k heap n old room last out cap rows vs more := by
  obtain ⟨mem, part, -⟩ := nextPlace_inside h.stage some
  obtain ⟨outer, others⟩ := nextPlace_apart h.stage some
  refine h.keeps fixed (h.stage.placed fixed some keep low_state low_fit) (.changes keep ?_)
    (List.forall_mem_cons.mpr ⟨fun v own => ?_, fun r mem v own => ?_⟩)
    (List.forall_mem_cons.mpr ⟨fun b own => others b ?_, fun r mem => ?_⟩)
  · exact List.forall_mem_cons.mpr ⟨h.stage.work.owned (r := (nextPlace out rows, 24))
      ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ mem), part⟩,
      fixed.frame.owned h.stage.work low_fit⟩
  · exact outer.mono_right (fixed.frame.slot _ 24 (Spare.fit (h.slots v own)))
  · obtain ⟨o, own', rfl⟩ := List.mem_map.mp mem
    exact (low_spare o own' _ (h.slots v own)).spots
  · simp only [List.mem_append]
    exact .inr (.inr (.inr own))
  · exact h.away ((E.slots low_fit r mem).trans fixed.frame.inside)

/-- A new block without an owner can be filled. -/
theorem Loaded.belowFill (h : Loaded H S base start E mine k m n old room last out cap rows vs
      ((t, j) :: more)) (fixed : EvalFixed p H lib S base start fs E)
    (keep : Changes ((t, j) :: spots E.sp lowSlots) m heap) :
    Loaded H S base start E mine k heap n old room last out cap rows vs ((t, j) :: more) := by
  have own : (t, j) ∈ (t, j) :: more ++ vs.flatMap Spare.blocks := by simp
  refine h.keeps fixed (h.stage.fill fixed keep low_state low_fit) (.changes keep ?_)
    (List.forall_mem_cons.mpr ⟨fun v mem => ?_, fun r mem v own' => ?_⟩)
    (List.forall_mem_cons.mpr ⟨h.moreApart List.mem_cons_self, fun r mem => ?_⟩)
  · exact List.forall_mem_cons.mpr ⟨h.stage.tempOwned own,
      fixed.frame.owned h.stage.work low_fit⟩
  · exact (h.stage.tempAway own).mono_right (fixed.frame.slot _ 24 (Spare.fit (h.slots v mem)))
  · obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    exact (low_spare o own _ (h.slots v own')).spots
  · exact h.away ((E.slots low_fit r mem).trans fixed.frame.inside)

/-- The frame of the helper. -/
private theorem below_frame (fixed : EvalFixed p H lib S base start fs E) :
    StackFrame S 4112 96 (E.sp + 18446744073709551520#64) :=
  fixed.frame.callee (inner := E.sp + 18446744073709551520#64) (taken := 96) (low := 4112)
    (by rw [BitVec.add_assoc]; exact (BitVec.add_zero _).symm) (by decide) (by decide) (by decide)

private theorem below_range : callRange (E.sp + 18446744073709551520#64) =
    (E.sp + 18446744073709547416#64, 4096) := by
  simp only [callRange, BitVec.add_assoc, BitVec.reduceAdd]

/-- A request adds a block without an owner. A large request uses up several
units of the room. -/
theorem Loaded.createBelowLarge (fixed : EvalFixed p H lib S base start fs E)
    (h : Loaded H S base start E mine (k + units j) u.mem n old room last out cap rows vs more)
    (call : Calling (E.sp + 18446744073709551520#64) fs g m (HeapService.new).base back u)
    (df : u.directionFlag = false) (user : back.toNat < 2 ^ 47) (count : u.regs 7 = word j)
    (pos : 0 < j) (limit : j ≤ largeLimit)
    (next : ∀ v, CallSite (E.sp + 18446744073709551520#64) fs g back v → v.regs 0 ≠ 0 →
      H.Keeps [(E.sp + 18446744073709547416#64, 4096)] u.mem v.mem →
      Loaded H S base start E mine k v.mem n old room last out cap rows vs
        ((v.regs 0, j) :: more) → Served p lib post v) : Served p lib post u := by
  obtain ⟨news, trail, own⟩ := h.stage.trail
  have scratch : ∃ r ∈ E.ranges, Part (callRange (E.sp + 18446744073709551520#64)) r :=
    ⟨E.range, List.mem_cons_self, below_range (E := E) ▸ E.slot _ _ (by decide)⟩
  refine createBlockLarge fixed.ses (below_frame fixed) (by decide) (by decide) call df user
    h.stage.work trail scratch count pos limit fun v site some keep work trail => ?_
  rw [below_range] at keep
  have wide : H.Keeps (spots E.sp lowSlots) u.mem v.mem := keep.parts
    (List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, .head (by decide)⟩)
  refine next v site some keep (h.step (os := lowSlots) fixed ?_ wide rfl
    (fun o mem z own => low_spare o mem z (by
      obtain ⟨v, own', rfl⟩ := List.mem_map.mp own
      exact h.slots v own')) low_fit)
  have away := h.stage.away (fixed.frame.slot 18446744073709547416#64 4200 (by decide))
  refine h.stage.after fixed wide (spots_apart low_state)
    (List.forall_mem_singleton.mpr (fixed.apart.mono (E.slot _ _ (by decide))))
    (List.forall_mem_singleton.mpr away.1)
    (List.forall_mem_singleton.mpr fun b mem => away.2 b (mem_stageBlocks mem))
    (work.perm ?_) ⟨_, trail, fun b mem => ?_⟩
  · have := List.perm_middle (a := (v.regs 0, j)) (l₁ := scriptBlocks old room ++
      stackBlocks out cap rows) (l₂ := (more ++ vs.flatMap Spare.blocks) ++ mine)
    simpa only [stageBlocks, List.append_assoc, List.cons_append] using this.symm
  · simp only [stageBlocks, List.mem_append, List.mem_cons, List.cons_append] at mem own ⊢
    rcases mem with mem | mem | mem | mem
    · exact .inr (own b (.inl mem))
    · exact .inr (own b (.inr (.inl mem)))
    · exact .inl mem
    · exact .inr (own b (.inr (.inr mem)))

/-- A request adds a block without an owner. -/
theorem Loaded.createBelow (fixed : EvalFixed p H lib S base start fs E)
    (h : Loaded H S base start E mine (k + 1) u.mem n old room last out cap rows vs more)
    (call : Calling (E.sp + 18446744073709551520#64) fs g m (HeapService.new).base back u)
    (df : u.directionFlag = false) (user : back.toNat < 2 ^ 47) (count : u.regs 7 = word j)
    (pos : 0 < j) (limit : j ≤ heapLimit)
    (next : ∀ v, CallSite (E.sp + 18446744073709551520#64) fs g back v → v.regs 0 ≠ 0 →
      H.Keeps [(E.sp + 18446744073709547416#64, 4096)] u.mem v.mem →
      Loaded H S base start E mine k v.mem n old room last out cap rows vs
        ((v.regs 0, j) :: more) → Served p lib post v) : Served p lib post u :=
  Loaded.createBelowLarge fixed (by rw [units_one limit]; exact h) call df user count pos
    (limit.trans (by decide)) next

/-- memmove fills such a block. -/
theorem Loaded.copyBelow (fixed : EvalFixed p H lib S base start fs E)
    (h : Loaded H S base start E mine k u.mem n old room last out cap rows vs ((t, j) :: more))
    (call : Calling (E.sp + 18446744073709551520#64) fs g m (HeapService.move).base back u)
    (df : u.directionFlag = false) (user : back.toNat < 2 ^ 47) (short : j < 2 ^ 47)
    (dst : u.regs 7 = t) (from_ : u.regs 6 = src) (count : u.regs 2 = word j)
    (read : UserSpan p.readable src j) (away : Apart S (src, j))
    (next : ∀ v, CallSite (E.sp + 18446744073709551520#64) fs g back v → v.regs 0 = t →
      Changes [(t, j), (E.sp + 18446744073709547416#64, 4096)] u.mem v.mem →
      ShaReply.argument v.mem t (word j) = ShaReply.argument u.mem src (word j) →
      Loaded H S base start E mine k v.mem n old room last out cap rows vs ((t, j) :: more) →
      Served p lib post v) : Served p lib post u := by
  refine copyBlock fixed.ses (below_frame fixed) (by decide) (by decide) call df user h.stage.work
    short dst from_ count ⟨(t, j), List.mem_append_left _ (by simp [stageBlocks]), .refl⟩ read away
    fun v site block keep data _ => ?_
  rw [below_range] at keep
  exact next v site block keep data (h.belowFill fixed (keep.parts (List.forall_mem_cons.mpr
    ⟨⟨_, List.mem_cons_self, .refl⟩, List.forall_mem_singleton.mpr
      ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .head (by decide)⟩⟩)))

end BtcLean.Impl.ISA.X86.Interpreter
