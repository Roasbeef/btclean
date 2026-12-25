import BtcLean.Impl.ISA.RV64.CoreEvalPushSpare

/-!
  # Storage calls from the push function on RV64

  The push function has its own frame below that of the handler. When it
  calls a storage function, the stack pointer is 112 bytes lower.

  Checked claims:
  * `Stage.askLower` and `Stage.copyLower`: the state of the handler does not
    depend on the memory below its frame.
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

/-- The state does not use it. -/
private theorem lower_gap : ∀ o ∈ [((18446744073709547408#64 : Word), 4096)], ∀ z ∈ stageSlots,
    SlotsApart o z := by decide

/-- A request from the push function. -/
theorem Stage.askLower (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap rows temp)
    (call : Calling (lowerSp E) g m (HeapService.new).base back u)
    (even : back.toNat % 2 = 0) (count : u.regs 10 = word j) (pos : 0 < j) (limit : j ≤ heapLimit)
    (next : ∀ v, CallSite (lowerSp E) g back v →
      H.Grant [callRange (lowerSp E)] u.mem v.mem j (v.regs 10) →
      Stage H S base start E mine k v.mem n old room last out cap rows ((v.regs 10, j) :: temp) →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨news, trail, own⟩ := h.trail
  refine createGranted fixed.ses (lower_frame fixed) (by decide) call even h.work trail
    ⟨E.range, List.mem_cons_self, lower_range (E := E) ▸ E.slot _ _ (by decide)⟩ count pos limit
    fun v site effect work trail => next v site effect ?_
  have keep := effect.keeps
  rw [lower_range] at keep
  have away := h.away (fixed.frame.slot 18446744073709547408#64 4096 (by decide))
  refine h.after fixed keep (spots_apart (os := [(18446744073709547408#64, 4096)]) lower_gap)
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
      Served p lib post v) : Served p lib post u := by
  obtain ⟨news, trail, own⟩ := h.trail
  have named : (a, j) ∈ stageBlocks old room out cap rows ((a, j) :: temp) := by simp [stageBlocks]
  have low : Part (callRange (lowerSp E)) S := (lower_frame fixed).slot _ _ (by decide)
  exact transfer fixed.ses (lower_frame fixed) (by decide) call even (.inl rfl) h.work trail
    ⟨E.range, List.mem_cons_self, lower_range (E := E) ▸ E.slot _ _ (by decide)⟩ dst from_ count
    short read (away.mono low) ⟨(a, j), List.mem_cons_of_mem _ (List.mem_append_left _ named),
      .refl⟩ ((h.away low).2 _ named) ⟨_, List.mem_append_right _ (own _ named), .refl⟩
    fun v site keep same result _ _ => next v site result keep (moved_argument short same)
      (h.fill (os := [(18446744073709547408#64, 4096)]) fixed
        (by simpa only [lower_range, spots, List.map_cons, List.map_nil] using keep) lower_gap
        (by decide))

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
