import BtcLean.Impl.ISA.X86.WitnessScriptEnter

/-!
  # The copy of one row on x86-64

  ExecuteWitnessScript copies each witness item into a vector of its own.
  An empty item gets no block and a single byte is copied without a call.

  Checked claims:
  * Every part of the copy loop has the expected registers and stores.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open Execute
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp src dst q a stop : Word} {r : Nat → Word}
  {f : Flags} {l : Nat}

/-- A count that one request allows is not negative. -/
private theorem positive (small : l ≤ 4000000) : decide ((word l).toInt < 0) = false := by
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [Counts.value (by omega)]; omega),
    Counts.value (by omega)]
  simp

/-- The test for more than one byte. -/
private theorem signedOne (small : l ≤ 4000000) :
    decide ((word l).toInt ≤ (1#64).toInt) = decide (l ≤ 1) := by
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [Counts.value (by omega)]; omega),
    Counts.value (by omega)]
  simp

/-- Stores that fill a header. -/
private theorem header (m : Memory) (dst x y z : Word) : Changes [(dst, 24)] m
    (storeLE 8 (storeLE 8 (storeLE 8 m (dst + 16#64) x) dst y) (dst + 8#64) z) := by
  have : Changes (spots dst [(0#64, 24)]) m
      (storeLE 8 (storeLE 8 (storeLE 8 m (dst + 16#64) x) dst y) (dst + 8#64) z) := by
    spot_changes
  simpa [spots] using this

/-- The header at `dst` describes a block of `l` bytes at `q` that has no
contents yet. -/
def Fresh (m : Memory) (dst q : Word) (l : Nat) : Prop :=
  readLE m dst 8 = q ∧ readLE m (dst + 8#64) 8 = q ∧ readLE m (dst + 16#64) 8 = q + word l

/-- The next item is measured and its new header is cleared. -/
theorem rowHead (linked : Linked p m) (room : StackRoom p 67632 176 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 144#64) (from_ : r 3 = src) (cell : readLE m (sp + 40#64) 8 = dst)
    (read : UserSpan p.readable src 24) (write : UserSpan p.writable dst 24)
    (apart : Apart (dst, 24) (src, 24)) (first : readLE m src 8 = a)
    (last : readLE m (src + 8#64) 8 = a + word l) (small : l ≤ 4000000) :
    CheckedArrives p ⟨executeEntry + 278, r, f, m, fs⟩ (fun t =>
      if l = 0 then t.pc = executeEntry + 250 ∧ t.fsBase = fs ∧ t.regs 1 = 0 ∧ t.regs 13 = 0 ∧
        (∀ j, j ≠ 0 → j ≠ 1 → j ≠ 12 → j ≠ 13 → j < 16 → t.regs j = r j) ∧
        Changes [(dst, 24)] m t.mem ∧ Fresh t.mem dst 0 0
      else ∃ heap, Calling sp fs (put r 12 (word l)) heap (HeapService.new).base
          (executeEntry + 190) t ∧ Changes [(dst, 24)] m heap ∧ t.regs 7 = word l) := by
  have ex := (linkedPiece linked .start).2
  replace linked := (linkedPiece linked .start).1
  simp only [Piece.image] at linked ex
  rw [show executeEntry + 278 = Piece.start.base + 278 by decide]
  have r0 : UserSpan p.readable src 8 := by simpa using read.field 0 8 (by decide)
  have r8 := read.field 8 8 (by decide)
  have w0 : UserSpan p.writable dst 8 := by simpa using write.field 0 8 (by decide)
  have wide : UserSpan p.writable dst 16 := by simpa using write.field 0 16 (by decide)
  have w16 := write.field 16 8 (by decide)
  have again : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (dst + 16#64) 0#64) dst 0#64)
      (dst + 8#64) 0#64) src 8 = a :=
    ((header m dst 0#64 0#64 0#64).read (Clear.apart (r := (src, 8))
      (List.forall_mem_singleton.mpr (apart.mono_right (.head (by decide)))))).trans first
  x86_steps 2 linked ex room [frame, from_, cell, last]
  by_cases none : l = 0
  · have same : (a + word l == a) = true := by simp [none, word]
    x86_steps 2 linked ex room [frame, from_, again, same, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] 250
    simp only [none, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, zeroLow, zeroLow,
      fun j n0 n1 n12 n13 lt => by
        simp [put_apply, n0, n1, n12, n13, show j ≠ 18 by omega, show j ≠ 19 by omega],
      header m dst _ _ _, ?_⟩
    unfold Fresh
    dsimp only
    stack_reads
    exact ⟨trivial, trivial, by decide⟩
  · have other : (a + word l == a) = false :=
      Counts.differ a (Nat.pos_of_ne_zero none) (by omega)
    x86_steps 1 linked ex room [frame, from_, again, other, Bool.not_false, ↓reduceIte]
    x86_steps 1 linked ex room [Counts.distance, positive small, Bool.false_eq_true,
      ↓reduceIte]
    x86_steps 1 linked ex room [top]
    simp only [none, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, _, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩,
      header m dst _ _ _, rfl⟩

/-- The block of the item has been allocated. A single byte is copied at
once. -/
theorem rowGranted (linked : Linked p m) (room : StackRoom p 67632 176 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 144#64) (from_ : r 3 = src) (size : r 12 = word l) (at_ : r 0 = q)
    (cell : readLE m (sp + 40#64) 8 = dst) (read : UserSpan p.readable src 24)
    (write : UserSpan p.writable dst 24) (first : readLE m src 8 = a)
    (last : readLE m (src + 8#64) 8 = a + word l) (small : l ≤ 4000000)
    (can : UserSpan p.readable a l) (own : UserSpan p.writable q l) (some : l ≠ 0) :
    CheckedArrives p ⟨executeEntry + 190, r, f, m, fs⟩ (fun t =>
      ∃ heap, Changes [(dst, 24)] m heap ∧ Fresh heap dst q l ∧
      if l = 1 then t.pc = executeEntry + 250 ∧ t.fsBase = fs ∧ t.regs 1 = q ∧
        t.regs 13 = word l ∧ (∀ j, j ∉ [0, 1, 6, 12, 13] → j < 16 → t.regs j = r j) ∧
        t.mem = storeLE 1 heap q (readLE heap a 1)
      else Calling sp fs (put (put r 12 (word l + q)) 13 (word l)) heap (HeapService.move).base
          (executeEntry + 247) t ∧ t.regs 7 = q ∧ t.regs 6 = a ∧ t.regs 2 = word l) := by
  have whole := linked
  have ex := (linkedPiece linked .start).2
  replace linked := (linkedPiece linked .start).1
  simp only [Piece.image] at linked ex
  rw [show executeEntry + 190 = Piece.start.base + 190 by decide]
  have r0 : UserSpan p.readable src 8 := by simpa using read.field 0 8 (by decide)
  have r8 := read.field 8 8 (by decide)
  have wide : UserSpan p.writable dst 16 := by simpa using write.field 0 16 (by decide)
  have w16 := write.field 16 8 (by decide)
  x86_steps 3 linked ex room [frame, from_, size, at_, cell, first, last, Counts.distance,
    signedOne small]
  have full : Fresh (storeLE 8 (storeLE 8 (storeLE 8 m (dst + 16#64) (word l + q)) dst q)
      (dst + 8#64) q) dst q l := by
    unfold Fresh
    stack_reads
    exact ⟨trivial, trivial, BitVec.add_comm _ _⟩
  by_cases one : l = 1
  · subst one
    have r1 : UserSpan p.readable a 1 := can
    have w1 : UserSpan p.writable q 1 := own
    simp only [le_refl, decide_true, ↓reduceIte]
    refine enterPiece .call 120 (whole.changes (header m dst _ _ _)
      (List.forall_mem_singleton.mpr write)) (by decide) fun code exT => ?_
    simp only [Piece.image] at code exT
    x86_steps 3 code exT room [top]
    exact ⟨by dsimp only; decide, _, .refl, _, header m dst _ _ _, full, by dsimp only; decide,
      rfl, rfl, rfl, fun j other lt => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
        simp [put_apply, other, show j ≠ 16 by omega, show j ≠ 17 by omega], rfl⟩
  · have many : decide (l ≤ 1) = false := decide_eq_false (by omega)
    simp only [many, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [top]
    refine ⟨by dsimp only; decide, _, .refl, _, header m dst _ _ _, full, ?_⟩
    simp only [one, ↓reduceIte]
    exact ⟨⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl, rfl⟩

/-- After memmove the start of the block is loaded again. -/
theorem rowMoved (linked : Linked p m) :
    CheckedArrives p ⟨executeEntry + 247, r, f, m, fs⟩ (fun t =>
      t.pc = executeEntry + 250 ∧ t.fsBase = fs ∧ t.regs 1 = r 0 ∧
      (∀ j, j ≠ 1 → t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linkedPiece linked .start).2
  replace linked := (linkedPiece linked .start).1
  simp only [Piece.image] at linked ex
  rw [show executeEntry + 247 = Piece.start.base + 247 by decide]
  x86_steps 1 linked ex linked [] 250
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, fun j n1 => by
    simp [put_apply, n1], rfl⟩

/-- The header is closed and the loop goes on or ends. -/
theorem rowNext (linked : Linked p m) (room : StackRoom p 67632 176 0 sp)
    (frame : r 5 = sp + 144#64) (from_ : r 3 = src) (cell : readLE m (sp + 40#64) 8 = dst)
    (at_ : r 1 = q) (size : r 13 = word l) (last : r 15 = stop)
    (write : UserSpan p.writable dst 24) :
    CheckedArrives p ⟨executeEntry + 250, r, f, m, fs⟩ (fun t =>
      t.pc = executeEntry + (if stop = src + 24#64 then 320 else 278) ∧ t.fsBase = fs ∧
      t.regs 0 = dst + 24#64 ∧ t.regs 3 = src + 24#64 ∧
      (∀ j, j ≠ 0 → j ≠ 1 → j ≠ 3 → t.regs j = r j) ∧
      t.mem = storeLE 8 (storeLE 8 m (dst + 8#64) (q + word l)) (sp + 40#64) (dst + 24#64)) := by
  have ex := (linkedPiece linked .start).2
  replace linked := (linkedPiece linked .start).1
  simp only [Piece.image] at linked ex
  rw [show executeEntry + 250 = Piece.start.base + 250 by decide]
  have w8 := write.field 8 8 (by decide)
  x86_steps 2 linked ex room [frame, from_, cell, at_, size, last]
  by_cases ends : stop = src + 24#64
  · x86_steps 1 linked ex room [frame, from_, ends, last, beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl,
      fun j n0 n1 n3 => by simp [put_apply, n0, n1, n3], rfl⟩
  · have test : (stop == src + 24#64) = false := beq_eq_false_iff_ne.mpr ends
    x86_steps 1 linked ex room [frame, from_, test, last, Bool.false_eq_true, ↓reduceIte] 278
    simp only [ends, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl,
      fun j n0 n1 n3 => by simp [put_apply, n0, n1, n3], rfl⟩

end BtcLean.Impl.ISA.X86.Witness
