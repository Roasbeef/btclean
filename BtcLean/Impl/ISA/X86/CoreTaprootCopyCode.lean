import BtcLean.Impl.ISA.HeapScriptTake
import BtcLean.Impl.ISA.X86.CoreTaprootAnnexCode
import BtcLean.Impl.ISA.X86.CoreTaprootRunPieces
import BtcLean.Impl.ISA.X86.WitnessProgramCopyCode

/-!
  # The copy of a tapscript in x86-64 VerifyWitnessProgram

  The script goes into a temporary object. A script with more than 28 bytes
  gets a block of its own.

  Checked claims:
  * The object is cleared, and a long script requests its block.
  * The capacity and the size are stored with the pointer to the block.
  * The loop copies every byte of the script.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)
open Witness (Linked programEntry)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {fs sp item a q : Word} {l i n : Nat}
  {r : Nat → Word} {f : Flags}

/-- A four-byte read gives the low half of the word at the same address. -/
private theorem low_half (m : Memory) (b : Word) :
    readLE m b 4 = ((readLE m b 8).truncate 32).zeroExtend 64 := by
  simp only [readLE]
  bv_decide

/-- The object for the copy is cleared and the script is measured. -/
theorem copyOpen (linked : Linked p m) (room : StackRoom p 67808 744 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 720#64) (df : (r dfSlot).getLsbD 0 = false)
    (slot : readLE m (sp + 16#64) 8 = item)
    (index : readLE m (sp + 24#64) 8 = 0) (read : UserSpan p.readable item 16)
    (first : readLE m item 8 = a) (last : readLE m (item + 8#64) 8 = a + word l)
    (small : l ≤ 4000000) :
    CheckedArrives p ⟨programEntry + 2282, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (spots sp [(16#64, 8), (56#64, 8), (304#64, 32)]) m heap ∧
      if l ≤ 28 then t.pc = programEntry + 2441 ∧ t.fsBase = fs ∧ t.regs 0 = sp + 304#64 ∧
        t.regs 1 = 0 ∧ t.regs 2 = a ∧ t.regs 12 = word l ∧
        (∀ j ∈ [3, 4, 5, 13, 14], t.regs j = r j) ∧ t.mem = heap ∧
        readLE heap (sp + 332#64) 4 = word l
      else Calling sp fs (put (put r 12 (a + word l)) 15 (sp + 304#64)) heap
        (HeapService.malloc).base (programEntry + 2365) t ∧ t.regs 7 = word l ∧
        readLE heap (sp + 56#64) 8 = word l ∧ readLE heap (sp + 16#64) 8 = a) := by
  have whole := linked
  have ex := (runPiece linked .copy).2
  replace linked := (runPiece linked .copy).1
  simp only [RunPiece.image] at linked ex
  rw [show programEntry + 2282 = RunPiece.copy.base + 0 by decide]
  have low := read.head 8 (by decide)
  have high := read.at_ 8 8 (by decide)
  have fill : UserSpan p.writable (sp + 304#64) 28 := room.store _ _ (by decide)
  x86_steps 1 linked ex room [top, frame, slot, first, last] 31
  refine ⟨high, low, ?_⟩
  x86_block linked 33
  x86_norm [frame]
  refine ⟨fill, ?_⟩
  rw [ite_eq_left ⟨df, fill.1⟩]
  have size : (BitVec.zeroExtend 64 (BitVec.truncate 32 7#64)).toNat = 7 := by decide
  have zero : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide
  simp only [size, zero]
  have keep : Changes (spots sp [(304#64, 28)]) m (repeatDword m (sp + 304#64) 7 0#64) :=
    fill_changes.mono (by simp [spots])
  have index : readLE (repeatDword m (sp + 304#64) 7 0#64) (sp + 24#64) 8 = 0 :=
    ((fill_changes (count := 7)).read (.single (SlotsApart.spots (sp := sp)
      (r := (304#64, 28)) (s := (24#64, 8)) (by decide)).reads)).trans index
  refine enterRun .copy 33 (whole.slots room keep (by decide)) (by decide) fun linked ex => ?_
  replace whole := whole.slots room keep (by decide)
  simp only [RunPiece.image] at linked ex
  generalize repeatDword m (sp + 304#64) 7 0#64 = heap at *
  replace keep : Changes (spots sp [(16#64, 8), (56#64, 8), (304#64, 32)]) m heap :=
    StackBlock.spots_cover keep (by decide)
  have small32 : ((word l).truncate 32).zeroExtend 64 = word l := Counts.low (by omega)
  have value : (word l).toNat = l := Counts.value (by omega)
  x86_steps 2 linked ex room [top, frame, small32, Counts.low28, value, Counts.distance,
    Counts.inline (show l < 2 ^ 64 by omega)]
  by_cases short : l ≤ 28
  · simp only [short, decide_true, ↓reduceIte]
    refine enterRun .weight 77 (whole.slots (os := [(332#64, 4)]) room (by spot_changes)
      (by decide)) (by decide) fun linked ex => ?_
    simp only [RunPiece.image] at linked ex
    x86_steps 1 linked ex room [frame]
    refine enterRun .copy 129 (whole.slots (os := [(332#64, 4)]) room (by spot_changes)
      (by decide)) (by decide) fun linked ex => ?_
    simp only [RunPiece.image] at linked ex
    x86_steps 2 linked ex room [frame, index, Counts.distance]
    refine ⟨by dsimp only; decide, _, .refl, _, ?_, by dsimp only; decide, rfl, rfl, rfl, rfl, rfl,
      by simp [put_apply], rfl, (StackReads.four ..).trans small32⟩
    exact keep.trans (by spot_changes)
  · simp only [short, decide_false, Bool.false_eq_true, ↓reduceIte]
    x86_steps 2 linked ex room [top, frame, small32]
    have half : readLE (storeLE 8 (storeLE 4 heap (sp + 332#64) (BitVec.zeroExtend 64
        (BitVec.truncate 32 0#64))) (sp + 56#64) (word l)) (sp + 56#64) 4 = word l := by
      rw [low_half, StackReads.eight, small32]
    x86_steps 1 linked ex room [top, half, small32]
    refine ⟨by dsimp only; decide, _, .refl, _, ?_,
      ⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
        by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, ?_, by stack_reads,
      by stack_reads⟩
    · exact keep.trans (by spot_changes)
    · simp [put_apply]

/-- The block for a long script is there. -/
theorem copyGranted (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (some : r 0 ≠ 0) (at_ : r 0 = q) (stop : r 12 = a + word l)
    (size : readLE m (sp + 56#64) 8 = word l) (from_ : readLE m (sp + 16#64) 8 = a)
    (index : readLE m (sp + 24#64) 8 = 0) (small : l ≤ 4000000) :
    CheckedArrives p ⟨programEntry + 2365, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 2441 ∧ t.fsBase = fs ∧ t.regs 0 = q ∧ t.regs 1 = 0 ∧ t.regs 2 = a ∧
      t.regs 12 = word l ∧ (∀ j ∈ [3, 4, 5, 13, 14], t.regs j = r j) ∧
      Changes (spots sp [(304#64, 32)]) m t.mem ∧
      Cells t.mem sp [(304#64, 8, q), (312#64, 4, word l), (332#64, 4, word (l + 29))]) := by
  have ex := (runPiece linked .copy).2
  replace linked := (runPiece linked .copy).1
  simp only [RunPiece.image] at linked ex
  rw [show programEntry + 2365 = RunPiece.copy.base + 83 by decide]
  have test : (r 0 == 0#64) = false := by simpa using some
  x86_steps 1 linked ex room [frame, size, test, Bool.false_eq_true, ↓reduceIte]
  have low : ((word l).truncate 32).zeroExtend 64 = word l := Counts.low (by omega)
  have big : (!decide ((((word l).truncate 32).zeroExtend 64).toNat <
      ((18446744073709551587#64).truncate 32 |>.zeroExtend 64).toNat)) = false := by
    rw [low, Counts.value (by omega)]
    simp only [Bool.not_eq_false', decide_eq_true_eq]
    exact Nat.lt_of_le_of_lt small (by decide)
  x86_steps 3 linked ex room [frame, size, from_, big, Bool.false_eq_true, ↓reduceIte] 135
  refine ⟨trivial, trivial, ?_⟩
  have frame' (g : Word) : put (put (put r 7 (word l)) 2 a) 1 g 5 = sp + 720#64 := frame
  have field (g : Word) : put (put (put r 7 (word l)) 2 a) 1 g 1 = g := rfl
  simp only [frame', field, BitVec.add_assoc, BitVec.reduceAdd]
  refine store_next linked ex (by stack_access room) fun linked => ?_
  x86_steps 1 linked ex room [frame, stop, index, Counts.distance] 159
  have grown : ((word l + 29#64).truncate 32).zeroExtend 64 = word (l + 29) := by
    rw [show word l + 29#64 = word (l + 29) from Counts.add l 29, Counts.low (by omega)]
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, at_, rfl, rfl, rfl,
    by simp [put_apply], by spot_changes, ?_⟩
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  stack_reads
  exact ⟨at_, low, (congrArg (fun w : Word => (w.truncate 32).zeroExtend 64) grown).trans
    (Counts.low (by omega))⟩

/-- One byte is copied. -/
private theorem copyByte (linked : Linked p m) (from_ : r 2 = a) (into : r 0 = q)
    (at_ : r 1 = word i) (size : r 12 = word l) (small : l ≤ 4000000) (lt : i < l)
    (read : UserSpan p.readable (a + word i) 1) (write : UserSpan p.writable (q + word i) 1) :
    CheckedArrives p ⟨programEntry + 2441, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 2441 ∧ t.fsBase = fs ∧ t.regs 1 = word (i + 1) ∧
      (∀ j, j ≠ 1 → j ≠ 6 → t.regs j = r j) ∧
      t.mem = storeLE 1 m (q + word i) (readLE m (a + word i) 1)) := by
  have ex := (runPiece linked .copy).2
  replace linked := (runPiece linked .copy).1
  simp only [RunPiece.image] at linked ex
  rw [show programEntry + 2441 = RunPiece.copy.base + 159 by decide]
  have test : (!word l == word i) = true := by
    rw [Counts.same (by omega) (by omega)]
    simpa using by omega
  x86_steps 1 linked ex linked [at_, size, test, ↓reduceIte]
  x86_steps 1 linked ex linked [from_, into, at_]
  x86_steps 1 linked ex linked [from_, into, at_] 159
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, Counts.add i 1,
    fun j one six => by simp [put_apply, one, six], rfl⟩

/-- The low byte of a loaded byte is the byte in memory. -/
private theorem byte_low (m : Memory) (a : Word) : (readLE m a 1).truncate 8 = m a := by
  simp [readLE]

/-- The loop copies the script. -/
theorem copyLoop (linked : Linked p m) (from_ : r 2 = a) (into : r 0 = q) (start : r 1 = 0)
    (size : r 12 = word l) (small : l ≤ 4000000) (read : UserSpan p.readable a l)
    (write : UserSpan p.writable q l) (apart : Apart (q, l) (a, l)) :
    CheckedArrives p ⟨programEntry + 2441, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 2446 ∧ t.fsBase = fs ∧ ByteCopy m t.mem q a l l ∧
      (∀ j, j ≠ 1 → j ≠ 6 → t.regs j = r j)) := by
  suffices ∀ i ≤ l, ∃ t, CheckedTrace p ⟨programEntry + 2441, r, f, m, fs⟩ t ∧
      t.pc = programEntry + 2441 ∧ t.fsBase = fs ∧
      ByteCopy m t.mem q a l i ∧ t.regs 1 = word i ∧ ∀ j, j ≠ 1 → j ≠ 6 → t.regs j = r j by
    obtain ⟨⟨c, g, f', heap, fs'⟩, path, pc, tls, copied, last, kept⟩ := this l le_rfl
    dsimp only at *
    subst pc tls
    have own : ∀ r ∈ [(q, l)], UserSpan p.writable r.1 r.2 := List.forall_mem_singleton.mpr write
    replace linked := linked.changes copied.changes own
    have ex := (runPiece linked .copy).2
    replace linked := (runPiece linked .copy).1
    simp only [RunPiece.image] at linked ex
    have done : CheckedArrives p ⟨programEntry + 2441, g, f', heap, fs'⟩ (fun t =>
        t.pc = programEntry + 2446 ∧ t.fsBase = fs' ∧ t.mem = heap ∧ t.regs = g) := by
      rw [show programEntry + 2441 = RunPiece.copy.base + 159 by decide]
      x86_steps 1 linked ex linked [last, (kept 12 (by decide) (by decide)).trans size,
        beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] 164
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩
    obtain ⟨-, t, path', pcT, tlsT, memT, regsT⟩ := done
    exact ⟨by dsimp only; decide, t, path.trans path', pcT, tlsT, memT ▸ copied, regsT ▸ kept⟩
  intro i bound
  induction i with
  | zero => exact ⟨_, .refl, rfl, rfl, .start, start, fun _ _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨⟨c, g, f', heap, fs'⟩, path, pc, tls, copied, index, kept⟩ := ih (by omega)
    dsimp only at *
    subst pc tls
    have own : ∀ r ∈ [(q, l)], UserSpan p.writable r.1 r.2 :=
      List.forall_mem_singleton.mpr write
    obtain ⟨-, t, step, pc', tls', index', kept', mem⟩ := copyByte (fs := fs') (f := f')
      (linked.changes copied.changes own) ((kept 2 (by decide) (by decide)).trans from_)
      ((kept 0 (by decide) (by decide)).trans into) index
      ((kept 12 (by decide) (by decide)).trans size) small (by omega) (read.field i 1 (by omega))
      (write.field i 1 (by omega))
    refine ⟨t, path.trans step, pc', tls', ?_, index', fun j one two =>
      (kept' j one two).trans (kept j one two)⟩
    rw [mem]
    exact copied.step (by omega) (by omega) apart.reads _ (byte_low ..)

end BtcLean.Impl.ISA.X86.CoreTaproot
