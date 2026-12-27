import BtcLean.Impl.ISA.X86.InterpreterBody

/-!
  # Rearranging only the top headers of the script stack on x86-64

  A stack opcode touches a fixed number of headers next to the end of the
  stack. The headers below them stay as they are.

  Checked claims:
  * `Stage.retop`: the state holds the new top elements if their headers are
    written and the blocks are the same up to their order.
  * `Stage.permute`: the same if the top elements only change places.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out head : Word} {E : EvalCall}
  {mine temp more os rs : List (Word × Nat)} {k n room cap i j a b : Nat} {last : List UInt8}
  {rows front mid new : List StackRow} {row : StackRow}

/-- Headers with different indexes do not overlap. -/
theorem headers_apart (small : cap ≤ 8000512) (before : i + a ≤ j) (fit : j + b ≤ cap) :
    Apart (out + word (24 * i), 24 * a) (out + word (24 * j), 24 * b) := by
  have at_ : out + word (24 * j) = out + word (24 * i) + word (24 * (j - i)) := by
    rw [BitVec.add_assoc, Counts.add]
    congr 3
    omega
  rw [at_]
  refine (Apart.behind _ ?_ ?_).symm <;> rw [Counts.value (by omega)] <;> omega

/-- A header survives changes that miss it. -/
theorem HeaderOf.changes {a : Word} (h : HeaderOf m a row) (keep : Changes rs m heap)
    (gap : ∀ r ∈ rs, Apart r (a, 24)) : HeaderOf heap a row := by
  have clear : Clear rs a 24 := .apart (r := (a, 24)) gap
  have c0 := clear.field 0 8 (by decide)
  rw [show a + BitVec.ofNat 64 0 = a by simp] at c0
  exact ⟨(keep.read c0).trans h.1, (keep.read (clear.field 8 8 (by decide))).trans h.2.1,
    (keep.read (clear.field 16 8 (by decide))).trans h.2.2⟩

/-- Every element of the stack has its header. -/
theorem Stage.headers (h : Stage H S base start E mine k m n old room last out cap front temp)
    (lt : i < front.length) : HeaderOf m (out + word (24 * i)) front[i] :=
  (at_iff.mp (h.stack.rows i lt)).1

/-- A header is apart from the header of the stack and from the frame. -/
theorem Stage.headerAway (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp) (pos : 0 < j)
    (le : i + j ≤ cap) :
    Apart (E.vec, 24) (out + word (24 * i), 24 * j) ∧
      Apart E.range (out + word (24 * i), 24 * j) := by
  have := h.stack.small
  have some : (out, 24 * cap) ∈ stageBlocks old room out cap rows temp ++ mine := by
    simp [stageBlocks, stackBlocks, blocks_some (ptr := out) (cap := 24 * cap) (by omega)]
  have part : Part (out + word (24 * i), 24 * j) (out, 24 * cap) := by
    refine Part.at_ (s := (out, 24 * cap)) (word (24 * i)) (24 * j) ?_
    rw [Counts.value (by omega)]
    dsimp only
    omega
  have outer := (h.work.away _ some).mono part
  exact ⟨(outer.mono_right fixed.inside).symm, (outer.mono_right fixed.frame.inside).symm⟩

/-- The headers next to the end of the stack have been written again. -/
theorem Stage.retop (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap (front ++ mid) temp)
    (some : cap ≠ 0) (le : front.length + j ≤ cap)
    (at_ : head = out + word (24 * front.length))
    (keep : Changes ((head, 24 * j) :: (E.vec + 8#64, 8) ::
      spots E.sp os) m heap)
    (gap : ∀ o ∈ os, ∀ z ∈ stageSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616)
    (headers : ∀ i (lt : i < new.length), HeaderOf heap (head + word (24 * i)) new[i])
    (holds : ∀ row ∈ new, RowHeld m row)
    (end_ : readLE heap (E.vec + 8#64) 8 = out + word (24 * (front.length + new.length)))
    (fits : new.length ≤ j) (short : ∀ row ∈ new, row.bytes.length ≤ 520)
    (same : (rowBlocks new ++ more).Perm (rowBlocks mid ++ temp)) :
    Stage H S base start E mine k heap n old room last out cap (front ++ new) more := by
  subst at_
  have small := h.stack.small
  have part : Part (out + word (24 * front.length), 24 * j) (out, 24 * cap) := by
    refine Part.at_ (s := (out, 24 * cap)) (word (24 * front.length)) (24 * j) ?_
    rw [Counts.value (by omega)]
    dsimp only
    omega
  refine h.restack fixed some (keep.parts (List.forall_mem_cons.mpr
    ⟨⟨_, List.mem_cons_self, part⟩, fun r mem => ⟨r, List.mem_cons_of_mem _ mem, .refl⟩⟩)) gap fit
    (fun i lt => ?_) (fun row mem => ?_) (by rw [end_, List.length_append])
    (by rw [List.length_append]; omega) (fun row mem => ?_) ?_
  · by_cases low : i < front.length
    · rw [List.getElem_append_left low]
      have header := h.headers (i := i) (by rw [List.length_append]; omega)
      rw [List.getElem_append_left low] at header
      obtain ⟨awayVec, awayFrame⟩ := h.headerAway fixed (i := i) (j := 1) one_pos (by omega)
      have below := headers_apart (out := out) (a := 1) (b := j) small low le
      rw [Nat.mul_one] at awayVec awayFrame below
      exact header.changes keep (List.forall_mem_cons.mpr
        ⟨below.symm, List.forall_mem_cons.mpr ⟨awayVec.mono (vecEnd E),
          fun r mem => awayFrame.mono (E.slots fit r mem)⟩⟩)
    · rw [List.getElem_append_right (by omega)]
      have header := headers (i - front.length) (by rw [List.length_append] at lt; omega)
      rw [BitVec.add_assoc, Counts.add] at header
      rwa [show 24 * front.length + 24 * (i - front.length) = 24 * i by omega] at header
  · rcases List.mem_append.mp mem with own | own
    · exact h.holds row (List.mem_append_left _ own)
    · exact holds row own
  · rcases List.mem_append.mp mem with own | own
    · exact h.short row (List.mem_append_left _ own)
    · exact short row own
  · simp only [rowBlocks, List.flatMap_append, List.append_assoc] at same ⊢
    exact same.append_left _

/-- The top elements have changed places. -/
theorem Stage.permute (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap (front ++ mid) temp)
    (some : mid ≠ []) (at_ : head = out + word (24 * front.length))
    (keep : Changes ((head, 24 * mid.length) :: spots E.sp [(56#64, 8)]) m heap)
    (headers : ∀ i (lt : i < new.length), HeaderOf heap (head + word (24 * i)) new[i])
    (same : new.Perm mid) :
    Stage H S base start E mine k heap n old room last out cap (front ++ new) temp := by
  subst at_
  have fits := h.stack.fits
  rw [List.length_append] at fits
  have pos := List.length_pos_iff.mpr some
  have small := h.stack.small
  have away : Clear ((out + word (24 * front.length), 24 * mid.length) ::
      spots E.sp [(56#64, 8)]) (E.vec + 8#64) 8 :=
    .apart (r := (E.vec + 8#64, 8)) (List.forall_mem_cons.mpr
      ⟨((h.headerAway fixed pos fits).1.mono (vecEnd E)).symm, fun r mem =>
        (fixed.apart.mono (E.slots (by decide) r mem)).mono_right (vecEnd E)⟩)
  refine h.retop fixed (by omega) fits rfl (keep.parts (List.forall_mem_cons.mpr
    ⟨⟨_, List.mem_cons_self, .refl⟩, fun r mem =>
      ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem), .refl⟩⟩)) (by decide) (by decide)
    headers (fun row mem => h.holds row (List.mem_append_right _ (same.mem_iff.mp mem)))
    ?_ same.length_eq.le
    (fun row mem => h.short row (List.mem_append_right _ (same.mem_iff.mp mem)))
    ((same.flatMap_right _).append_right _)
  rw [keep.read away, h.stack.last, List.length_append, same.length_eq]

/-- The end of the stack has moved back over cleared headers. -/
theorem Stage.cut (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap
      (front ++ List.replicate j noRow) temp) (pos : j ≠ 0)
    (keep : Changes ((E.vec + 8#64, 8) :: spots E.sp os) m heap)
    (gap : ∀ o ∈ os, ∀ z ∈ stageSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616)
    (end_ : readLE heap (E.vec + 8#64) 8 = out + word (24 * front.length)) :
    Stage H S base start E mine k heap n old room last out cap front temp := by
  have fits := h.stack.fits
  rw [List.length_append, List.length_replicate] at fits
  have none : rowBlocks (List.replicate j noRow) = [] := by
    simp [rowBlocks, StackRow.blocks, scriptBlocks]
  simpa using h.retop (new := []) (more := temp) fixed (by omega) (j := j) fits rfl
    (keep.mono fun r mem => List.mem_cons_of_mem _ mem) gap fit (fun i lt => absurd lt (by simp))
    (by simp) (by simpa using end_) (by simp) (by simp) (by rw [none]; simp [rowBlocks])

end BtcLean.Impl.ISA.X86.Interpreter
