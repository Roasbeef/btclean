import BtcLean.Impl.ISA.RV64.CoreEvalPushSpare

/-!
  # Storage calls from the push function on RV64

  The push function has its own frame below that of the handler. When it
  calls a storage function, the stack pointer is 112 bytes lower.

  Checked claims:
  * `Stage.askBelow` and `Stage.copyBelow`: the state of the handler does not
    depend on the memory below its frame. This holds for every function that
    the handler calls.
  * `Loaded.askBelow` and `Loaded.moveBelow`: neither do the vectors in the
    frame.
  * `Stage.askLower` and `Stage.copyLower`: the same for the push function.
  * `Stage.lowerTrail`: changes to the frame of the push function, the next
    header, the end of the stack and new blocks keep the bound on all
    changes.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap first : Memory} {cell old out a back src : Word} {E : EvalCall}
  {mine temp news rs : List (Word × Nat)} {k n j room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u : State} {post : State → Prop}

/-- The stack pointer of the push function. -/
abbrev lowerSp (E : EvalCall) : Word := E.sp + 18446744073709551504#64

/-- The frame of the push function. -/
theorem lower_frame (fixed : EvalFixed p H lib S base start cell E) :
    StackFrame S 4096 112 (lowerSp E) :=
  fixed.frame.callee (inner := lowerSp E) (taken := 112) (low := 4096)
    (by rw [BitVec.add_assoc]; exact (BitVec.add_zero _).symm) (by decide) (by decide) (by decide)

/-- The memory for the storage functions as a slot. -/
theorem lower_range : callRange (lowerSp E) = (E.sp + 18446744073709547408#64, 4096) := by
  rw [callRange, BitVec.add_assoc]
  rfl

/-- It is in the range of an insertion. -/
theorem lower_grow : Part (callRange (lowerSp E)) (growRange (E.sp - 112#64)) := by
  have at_ : lowerSp E = E.sp - 112#64 := by rw [BitVec.sub_eq_add_neg]; rfl
  rw [at_]
  exact growRange_slot _ _ (by decide)

/-- A function that the handler calls has its own stack pointer `inner` and a
frame of `d` bytes. The storage functions use the memory at `c` from the stack
pointer of the handler. -/
structure Callee (S : Word × Nat) (E : EvalCall) (inner c : Word) (d : Nat) : Prop where
  /-- The frame is on the shared stack. -/
  frame : StackFrame S 4096 d inner
  /-- The memory for the storage functions. -/
  range : callRange inner = (E.sp + c, 4096)
  /-- The state between two steps does not use it. -/
  state : ∀ z ∈ stageSlots, SlotsApart (c, 4096) z
  /-- The vectors in the frame do not use it. -/
  spare : ∀ z ∈ spareSlots, SlotsApart (c, 4096) z
  /-- It is in the frame of the interpreter. -/
  fit : (c + 65776#64).toNat + 4096 ≤ 67520

/-- The memory for the storage functions is on the shared stack. -/
theorem Callee.low {inner c : Word} {d : Nat} (h : Callee S E inner c d) :
    Part (callRange inner) S := h.frame.slot _ _ (by simp)

/-- A request from such a function. A large request uses up several units of
the room. -/
theorem Stage.askBelowLarge {inner c : Word} {d : Nat} (callee : Callee S E inner c d)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + units j) u.mem n old room last out cap rows temp)
    (call : Calling inner g m (HeapService.new).base back u)
    (even : back.toNat % 2 = 0) (count : u.regs 10 = word j) (pos : 0 < j) (limit : j ≤ largeLimit)
    (next : ∀ v, CallSite inner g back v →
      H.Grant [callRange inner] u.mem v.mem j (v.regs 10) →
      Stage H S base start E mine k v.mem n old room last out cap rows ((v.regs 10, j) :: temp) →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨news, trail, own⟩ := h.trail
  refine createGrantedLarge fixed.ses callee.frame (by simp) call even h.work trail
    ⟨E.range, List.mem_cons_self, callee.range ▸ E.slot _ _ callee.fit⟩ count pos limit
    fun v site effect work trail => next v site effect ?_
  have keep := effect.keeps
  rw [callee.range] at keep
  have away := h.away (fixed.frame.slot c 4096 callee.fit)
  refine h.after fixed keep (spots_apart (os := [(c, 4096)])
    (List.forall_mem_singleton.mpr callee.state))
    (List.forall_mem_singleton.mpr (fixed.apart.mono (E.slot _ _ callee.fit)))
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

/-- A request from such a function. -/
theorem Stage.askBelow {inner c : Word} {d : Nat} (callee : Callee S E inner c d)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap rows temp)
    (call : Calling inner g m (HeapService.new).base back u)
    (even : back.toNat % 2 = 0) (count : u.regs 10 = word j) (pos : 0 < j) (limit : j ≤ heapLimit)
    (next : ∀ v, CallSite inner g back v →
      H.Grant [callRange inner] u.mem v.mem j (v.regs 10) →
      Stage H S base start E mine k v.mem n old room last out cap rows ((v.regs 10, j) :: temp) →
      Served p lib post v) : Served p lib post u :=
  Stage.askBelowLarge callee fixed (by rw [units_one limit]; exact h) call even count pos
    (limit.trans (by decide)) next

/-- memmove from such a function fills a new block. -/
theorem Stage.copyBelow {inner c : Word} {d : Nat} (callee : Callee S E inner c d)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows ((a, j) :: temp))
    (call : Calling inner g m (HeapService.move).base back u)
    (even : back.toNat % 2 = 0) (short : j < 2 ^ 64) (dst : u.regs 10 = a) (from_ : u.regs 11 = src)
    (count : u.regs 12 = word j) (read : Span p.readable src j) (away : Apart S (src, j))
    (next : ∀ v, CallSite inner g back v → v.regs 10 = a →
      Changes [(a, j), callRange inner] u.mem v.mem →
      ShaReply.argument v.mem a (word j) = ShaReply.argument u.mem src (word j) →
      Stage H S base start E mine k v.mem n old room last out cap rows ((a, j) :: temp) →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨news, trail, own⟩ := h.trail
  have named : (a, j) ∈ stageBlocks old room out cap rows ((a, j) :: temp) := by simp [stageBlocks]
  exact transfer fixed.ses callee.frame (by simp) call even (.inl rfl) h.work trail
    ⟨E.range, List.mem_cons_self, callee.range ▸ E.slot _ _ callee.fit⟩ dst from_ count
    short read (away.mono callee.low) ⟨(a, j), List.mem_cons_of_mem _
      (List.mem_append_left _ named), .refl⟩ ((h.away callee.low).2 _ named)
    ⟨_, List.mem_append_right _ (own _ named), .refl⟩
    fun v site keep same result _ _ => next v site result keep (moved_argument short same)
      (h.fill (os := [(c, 4096)]) fixed
        (by simpa only [callee.range, spots, List.map_cons, List.map_nil] using keep)
        (List.forall_mem_singleton.mpr callee.state) (List.forall_mem_singleton.mpr callee.fit))

/-- A request while the frame of the handler holds vectors. A large request
uses up several units of the room. -/
theorem Loaded.askBelowLarge {inner c : Word} {d : Nat} {vs : List Spare}
    (callee : Callee S E inner c d) (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine (k + units j) u.mem n old room last out cap rows vs temp)
    (call : Calling inner g m (HeapService.new).base back u)
    (even : back.toNat % 2 = 0) (count : u.regs 10 = word j) (pos : 0 < j) (limit : j ≤ largeLimit)
    (next : ∀ v, CallSite inner g back v → v.regs 10 ≠ 0 →
      H.Keeps [callRange inner] u.mem v.mem →
      Loaded H S base start E mine k v.mem n old room last out cap rows vs
        ((v.regs 10, j) :: temp) → Served p lib post v) : Served p lib post u := by
  refine h.stage.askBelowLarge callee fixed call even count pos limit fun v site effect stage =>
    next v site effect.nonzero effect.keeps (h.step (os := [(c, 4096)]) fixed stage ?_ rfl
      (List.forall_mem_singleton.mpr fun z own => ?_) (List.forall_mem_singleton.mpr callee.fit))
  · have keep := effect.keeps
    rw [callee.range] at keep
    exact keep
  · obtain ⟨v, own', rfl⟩ := List.mem_map.mp own
    exact callee.spare _ (h.slots v own')

/-- A request while the frame of the handler holds vectors. -/
theorem Loaded.askBelow {inner c : Word} {d : Nat} {vs : List Spare}
    (callee : Callee S E inner c d) (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine (k + 1) u.mem n old room last out cap rows vs temp)
    (call : Calling inner g m (HeapService.new).base back u)
    (even : back.toNat % 2 = 0) (count : u.regs 10 = word j) (pos : 0 < j) (limit : j ≤ heapLimit)
    (next : ∀ v, CallSite inner g back v → v.regs 10 ≠ 0 →
      H.Keeps [callRange inner] u.mem v.mem →
      Loaded H S base start E mine k v.mem n old room last out cap rows vs
        ((v.regs 10, j) :: temp) → Served p lib post v) : Served p lib post u :=
  Loaded.askBelowLarge callee fixed (by rw [units_one limit]; exact h) call even count pos
    (limit.trans (by decide)) next

/-- The copy of the contents to a new block. -/
theorem Loaded.moveBelow {inner c : Word} {d : Nat} {vs : List Spare}
    (callee : Callee S E inner c d) (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine k u.mem n old room last out cap rows vs ((a, j) :: temp))
    (call : Calling inner g m (HeapService.move).base back u)
    (even : back.toNat % 2 = 0) (short : j < 2 ^ 64) (dst : u.regs 10 = a) (from_ : u.regs 11 = src)
    (count : u.regs 12 = word j) (read : Span p.readable src j) (away : Apart S (src, j))
    (next : ∀ v, CallSite inner g back v → v.regs 10 = a →
      Changes [(a, j), callRange inner] u.mem v.mem →
      ShaReply.argument v.mem a (word j) = ShaReply.argument u.mem src (word j) →
      Loaded H S base start E mine k v.mem n old room last out cap rows vs ((a, j) :: temp) →
      Served p lib post v) : Served p lib post u := by
  have own : (a, j) ∈ (a, j) :: temp ++ vs.flatMap Spare.blocks := by simp
  refine h.stage.copyBelow callee fixed call even short dst from_ count read away
    fun v site block keep same stage => next v site block keep same
      (h.keeps fixed stage (.changes keep ?_) ?_ ?_)
  · exact List.forall_mem_cons.mpr ⟨h.stage.tempOwned own, List.forall_mem_singleton.mpr
      (h.stage.work.owned ⟨S, List.mem_cons_self, callee.low⟩)⟩
  · refine List.forall_mem_cons.mpr ⟨fun v mem => (h.stage.tempAway own).mono_right
      (fixed.frame.slot _ 24 (Spare.fit (h.slots v mem))), List.forall_mem_singleton.mpr
        fun v mem => ?_⟩
    rw [callee.range]
    exact (callee.spare _ (h.slots v mem)).spots
  · exact List.forall_mem_cons.mpr ⟨h.moreApart List.mem_cons_self,
      List.forall_mem_singleton.mpr (h.away callee.low)⟩

/-- The push function is one of them. -/
theorem lower_callee (fixed : EvalFixed p H lib S base start cell E) :
    Callee S E (lowerSp E) 18446744073709547408#64 112 :=
  ⟨lower_frame fixed, lower_range, by decide, by decide, by decide⟩

/-- A request from the push function. A large request uses up several units of
the room. -/
theorem Stage.askLowerLarge (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + units j) u.mem n old room last out cap rows temp)
    (call : Calling (lowerSp E) g m (HeapService.new).base back u)
    (even : back.toNat % 2 = 0) (count : u.regs 10 = word j) (pos : 0 < j) (limit : j ≤ largeLimit)
    (next : ∀ v, CallSite (lowerSp E) g back v →
      H.Grant [callRange (lowerSp E)] u.mem v.mem j (v.regs 10) →
      Stage H S base start E mine k v.mem n old room last out cap rows ((v.regs 10, j) :: temp) →
      Served p lib post v) : Served p lib post u :=
  h.askBelowLarge (lower_callee fixed) fixed call even count pos limit next

/-- A request from the push function. -/
theorem Stage.askLower (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap rows temp)
    (call : Calling (lowerSp E) g m (HeapService.new).base back u)
    (even : back.toNat % 2 = 0) (count : u.regs 10 = word j) (pos : 0 < j) (limit : j ≤ heapLimit)
    (next : ∀ v, CallSite (lowerSp E) g back v →
      H.Grant [callRange (lowerSp E)] u.mem v.mem j (v.regs 10) →
      Stage H S base start E mine k v.mem n old room last out cap rows ((v.regs 10, j) :: temp) →
      Served p lib post v) : Served p lib post u :=
  Stage.askLowerLarge fixed (by rw [units_one limit]; exact h) call even count pos
    (limit.trans (by decide)) next

/-- memmove from the push function fills a new block. -/
theorem Stage.copyLower (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows ((a, j) :: temp))
    (call : Calling (lowerSp E) g m (HeapService.move).base back u)
    (even : back.toNat % 2 = 0) (short : j < 2 ^ 64) (dst : u.regs 10 = a) (from_ : u.regs 11 = src)
    (count : u.regs 12 = word j) (read : Span p.readable src j) (away : Apart S (src, j))
    (next : ∀ v, CallSite (lowerSp E) g back v → v.regs 10 = a →
      Changes [(a, j), callRange (lowerSp E)] u.mem v.mem →
      ShaReply.argument v.mem a (word j) = ShaReply.argument u.mem src (word j) →
      Stage H S base start E mine k v.mem n old room last out cap rows ((a, j) :: temp) →
      Served p lib post v) : Served p lib post u :=
  h.copyBelow (lower_callee fixed) fixed call even short dst from_ count read away next

/-- The changes of the push function keep the bound. -/
theorem Stage.lowerTrail (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (trail : HeapTrail H (appendRanges E out cap []) first m news) (some : rows.length < cap)
    (keep : Changes rs m heap)
    (inside : ∀ r ∈ rs, r ∈ news ∧ r ∈ temp ∨ Part r (growRange (E.sp - 112#64)) ∨
      r = (nextPlace out rows, 24) ∨ r = (E.vec + 8#64, 8)) :
    HeapTrail H (appendRanges E out cap []) first heap news := by
  obtain ⟨mem, part, -⟩ := nextPlace_inside h some
  have pos : 24 * cap ≠ 0 := by omega
  have low : Part (growRange (E.sp - 112#64)) S := by
    have := fixed.frame.slots (os := growSlots) (by decide)
    rw [growSlots_spots] at this
    exact this _ (List.mem_singleton_self _)
  refine trail.changes keep (fun r own => ?_) fun r own => ?_
  · rcases inside r own with ⟨-, own⟩ | own | rfl | rfl
    · exact h.tempOwned own
    · exact h.work.owned ⟨S, List.mem_cons_self, own.trans low⟩
    · exact h.work.owned ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ mem), part⟩
    · exact h.work.owned ⟨S, List.mem_cons_self, (vecEnd E).trans fixed.inside⟩
  · rcases inside r own with ⟨own, -⟩ | own | rfl | rfl
    · exact ⟨r, List.mem_append_right _ own, .refl⟩
    · exact ⟨growRange (E.sp - 112#64), by simp [appendRanges, growRanges], own⟩
    · exact ⟨(out, 24 * cap), by simp [appendRanges, growRanges, blocks_some pos], part⟩
    · exact ⟨(E.vec, 24), by simp [appendRanges, growRanges], vecEnd E⟩

end BtcLean.Impl.ISA.RV64.CoreEval
