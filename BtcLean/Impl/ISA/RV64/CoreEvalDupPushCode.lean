import BtcLean.Impl.ISA.RV64.CoreEvalAppendStore
import BtcLean.Impl.ISA.RV64.CoreEvalDupCode
import BtcLean.Impl.ISA.RV64.CoreEvalDupSite

/-!
  # The code of DUP that adds the copy on RV64

  Checked claims:
  * `dupAppend`: the code does all steps that add an element. It ends before
    the release of the temporary vector.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (StackReads.beyond StackReads.beyondTop)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {E : EvalCall} {out ptr b : Word}
  {cap n len : Nat} {u : State}

/-- After the push the temporary vector is released, unless it is empty. The
address `free` starts the release, and X25 holds the block. -/
def Releasing (E : EvalCall) (free ptr : Word) (len : Nat) (t : State) : Prop :=
  EvalHold E t.regs ∧
    if len = 0 then t.pc = evalEntry + 460 else t.pc = free ∧ t.regs 25 = ptr

/-- The new header is cleared and the block is requested. -/
private theorem dupClear (site : DupSite E (placeAt out n) (out + word (24 * cap)) len ⟨pc, r, m⟩)
    (at_ : Appending p E out cap n (E.sp + 648#64) ptr len m)
    (ranges : AppendRoom p E out cap n (E.sp + 648#64)) (short : len ≤ 520) :
    CheckedArrives p ⟨pc, r, m⟩ fun t =>
      Changes ((placeAt out n, 24) :: spots E.sp []) m t.mem ∧ Cells t.mem E.sp [] ∧
      EvalHold E t.regs ∧ Regs [(26, placeAt out n), (20, word len)] t.regs ∧
      if len = 0 then t.pc = evalEntry + 11408 + 2#64 ∧ t.regs 15 = 0
      else t.pc = (HeapService.new).base ∧ t.regs 1 = evalEntry + 11408 ∧ t.regs 10 = word len := by
  obtain ⟨pcE, hold, size, zero, last, stop⟩ := site
  dsimp only at pcE hold size zero last stop
  obtain ⟨r2, -⟩ := hold.all
  have whole := at_.linked
  have room := ranges.room
  have differ : (placeAt out n == out + word (24 * cap)) = false := by simpa using ranges.some
  have write := ranges.write
  have even := ranges.even
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  have w16 := field_access write even 16#64 8 (by decide) (by decide)
  have w0 := first_access write even 8 (by decide) (by decide)
  by_cases none : len = 0
  · subst none
    simp only [dupTest, ↓reduceIte] at pcE
    subst pcE
    refine enterPiece .late 18 whole (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 4 code ex room [r2, last, stop, differ, zero rfl, bne, beq_self_eq_true]
    rv_steps 2 code ex room [r2, zero rfl, bne, beq_self_eq_true]
    exact ⟨_, .refl, by rv_objects, by simp [Cells], hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, put_apply, last, size], by dsimp only; decide, rfl⟩
  · simp only [dupTest, none, ↓reduceIte] at pcE
    subst pcE
    refine enterPiece .dup 132 whole (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 2 code ex room [r2, last, stop, differ]
    refine enterPiece .mid 1004 whole (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 4 code ex room [r2, last, stop, size]
    simp only [none, ↓reduceIte]
    exact ⟨_, .refl, by rv_objects, by simp [Cells], hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, put_apply, last, size], by dsimp only [HeapService.base]; decide, rfl, rfl⟩

/-- The header receives the block, and at most one byte is copied here. -/
private theorem dupStored (short : len ≤ 520) (null : len = 0 ↔ ptr = 0)
    (at_ : Appending p E out cap n (E.sp + 648#64) ptr len m)
    (ranges : AppendRoom p E out cap n (E.sp + 648#64)) (hold : EvalHold E r)
    (regs : Regs [(26, placeAt out n), (20, word len)] r) (r15 : r 15 = b)
    (byte : len = 1 → SingleByte p E (placeAt out n) (E.sp + 648#64) ptr b) :
    CheckedArrives p ⟨evalEntry + 11408 + 2#64, r, m⟩ fun t =>
      if len ≤ 1 then
        Changes [(b, len), (placeAt out n, 24), (E.vec + 8#64, 8)] m t.mem ∧
          Written E (placeAt out n) b len t.mem ∧ (len = 1 → t.mem b = m ptr) ∧
          Releasing E (evalEntry + 4764) ptr len t
      else Changes [(placeAt out n, 24)] m t.mem ∧ readLE t.mem (placeAt out n) 8 = b ∧
        readLE t.mem (placeAt out n + 16#64) 8 = b + word len ∧ EvalHold E t.regs ∧
        Regs [(26, placeAt out n), (8, word len), (25, ptr)] t.regs ∧
        t.pc = (HeapService.move).base ∧ t.regs 1 = evalEntry + 11458 ∧ t.regs 10 = b ∧
        t.regs 11 = ptr ∧ t.regs 12 = word len := by
  obtain ⟨r2, r3, r4, r9, -⟩ := hold.all
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r26, r20, -⟩ := regs
  have whole := at_.linked
  have room := ranges.room
  have source := at_.source
  have end_ := at_.sourceEnd
  have away : DisjointRead (placeAt out n) 24 (E.sp - BitVec.ofNat 64 65776) 67520 :=
    ranges.frame.symm.reads
  have write := ranges.write
  have even := ranges.even
  rw [show evalEntry + 11408 + 2#64 = evalEntry + 11410 by decide]
  replace end_ : readLE m (E.sp + 656#64) 8 = ptr + word len := by
    rwa [BitVec.add_assoc] at end_
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  have w16 := field_access write even 16#64 8 (by decide) (by decide)
  have w0 := first_access write even 8 (by decide) (by decide)
  have v8 := field_access ranges.vecRead ranges.vecEven 8#64 8 (by decide) (by decide)
  have x8 := field_access ranges.vecWrite ranges.vecEven 8#64 8 (by decide) (by decide)
  have cond := signedUpTo (n := len) (k := 1) (by omega) (by decide)
  refine enterPiece .mid 1030 whole (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 4 code ex room [r2, r26, r15, r20, source, end_, StackReads.beyond away,
    StackReads.beyondTop away, X86.Counts.distance, X86.Counts.span]
  obtain ⟨heap, eq⟩ : ∃ heap, heap = storeLE 8 (storeLE 8 (storeLE 8 m (placeAt out n) b)
      (placeAt out n + 8#64) b) (placeAt out n + 16#64) (b + word len) := ⟨_, rfl⟩
  obtain ⟨built, one, two, now⟩ := at_.headed ranges eq
  rw [← eq] at code ⊢
  by_cases small : len ≤ 1
  · simp only [small, ↓reduceIte]
    have last := now.last
    rv_norm [cond, small]
    refine enterPiece .late 764 now.linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    have same := X86.Counts.same (n := len) (k := 1) (by omega) (by decide)
    rw [show word 1 = 1#64 from rfl] at same
    by_cases single : len = 1
    · subst single
      obtain ⟨from_, into, -⟩ := byte rfl
      have same : (word 1 == 1#64) = true := by decide
      rv_steps 1 code ex room [same]
      refine enterPiece .tail 684 now.linked (by decide) fun code ex => ?_
      simp only [Piece.image] at code ex
      rv_steps 1 code ex room [r9, last, r15] 698
      obtain ⟨heap1, eq1⟩ : ∃ heap1, heap1 = storeLE 1 heap b (readLE heap ptr 1) := ⟨_, rfl⟩
      obtain ⟨atT, oneT, twoT, rest⟩ := at_.short ranges byte built one two small (last := heap1)
        (by rw [ite_eq_left rfl]; exact eq1)
      rw [← eq1] at code ⊢
      rv_steps 3 code ex room [r9, r26]
      obtain ⟨keep, done⟩ := Appending.written ranges oneT twoT rfl
      exact ⟨_, .refl, (rest _ keep).1, done, fun _ => (rest _ keep).2 rfl,
        hold.keep (by simp [evalKept, put_apply]), by dsimp only; decide, rfl⟩
    · have none : len = 0 := by omega
      subst none
      have same : (word 0 == 1#64) = false := by decide
      have zero : ptr = 0 := null.mp rfl
      rv_steps 1 code ex room [same]
      rv_steps 3 code ex room [r9, r15, r26, last]
      obtain ⟨keep, done⟩ := Appending.written (len := 0) ranges one two rfl
      rw [show b + word 0 = b from BitVec.add_zero b] at keep done
      refine enterPiece .dup 156 (now.linked.changes keep (by simpa using ⟨ranges.write,
        x8.2⟩)) (by decide) fun code ex => ?_
      simp only [Piece.image] at code ex
      rv_steps 2 code ex room [zero, bne, beq_self_eq_true]
      refine ⟨_, .refl, (built.wider.trans keep).behind, done, nofun,
        hold.keep (by simp [evalKept, put_apply]), ?_⟩
      simp only [↓reduceIte]
      decide
  · simp only [small, ↓reduceIte]
    rv_norm [cond, small]
    rv_steps 1 code ex room [r2]
    exact ⟨_, .refl, built, one, two, hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, put_apply, r26], by dsimp only [HeapService.base]; decide, rfl, r15, rfl, rfl⟩

/-- memmove has filled the new block. The end of the contents and the new end
of the stack are stored. -/
private theorem dupLast (pos : len ≠ 0) (hold : EvalHold E r)
    (at_ : Appending p E out cap n (E.sp + 648#64) ptr len m)
    (ranges : AppendRoom p E out cap n (E.sp + 648#64))
    (first : readLE m (placeAt out n) 8 = b)
    (stop : readLE m (placeAt out n + 16#64) 8 = b + word len)
    (regs : Regs [(26, placeAt out n), (8, word len), (25, ptr)] r) (r10 : r 10 = b) :
    CheckedArrives p ⟨evalEntry + 11458, r, m⟩ fun t =>
      Changes [(placeAt out n, 24), (E.vec + 8#64, 8)] m t.mem ∧
        Written E (placeAt out n) b len t.mem ∧ Releasing E (evalEntry + 4764) ptr len t := by
  obtain ⟨r2, r3, r4, r9, -⟩ := hold.all
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r26, r8, r25, -⟩ := regs
  have last := at_.last
  have w8 := field_access ranges.write ranges.even 8#64 8 (by decide) (by decide)
  have v8 := field_access ranges.vecRead ranges.vecEven 8#64 8 (by decide) (by decide)
  have x8 := field_access ranges.vecWrite ranges.vecEven 8#64 8 (by decide) (by decide)
  refine enterPiece .mid 1078 at_.linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 3 code ex ranges [r9, r26, r8, r10, last]
  obtain ⟨keep, done⟩ := Appending.written ranges first stop rfl
  refine ⟨_, .refl, keep, done, hold.keep (by simp [evalKept, put_apply]), ?_⟩
  simp only [pos, ↓reduceIte]
  exact ⟨by decide, r25⟩

/-- operator new returns the block. -/
private theorem dupTaken (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 11408, r, m⟩ fun t =>
      t = ⟨evalEntry + 11408 + 2#64, Btcd.RiscV.put r 15 (r 10), m⟩ := by
  refine enterPiece .mid 1028 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rw [show evalEntry + 11408 + 2#64 = Piece.mid.base + 1030 by decide]
  rv_steps 1 code ex linked [] 1030
  exact ⟨_, .refl, rfl⟩

/-- A full stack goes to the growing insertion. -/
private theorem dupFull (site : DupSite E (placeAt out n) (out + word (24 * n)) len ⟨pc, r, m⟩)
    (at_ : Appending p E out n n (E.sp + 648#64) ptr len m) :
    CheckedArrives p ⟨pc, r, m⟩ fun t => t.mem = m ∧ EvalHold E t.regs ∧
      Regs [] t.regs ∧ t.pc = growEntry ∧ t.regs 1 = evalEntry + 4752 ∧ t.regs 10 = E.vec ∧
      t.regs 11 = placeAt out n ∧ t.regs 12 = E.sp + 648#64 := by
  obtain ⟨pcE, hold, size, zero, last, stop⟩ := site
  dsimp only at pcE hold size zero last stop
  obtain ⟨r2, r3, r4, r9, -⟩ := hold.all
  have whole := at_.linked
  have same : (placeAt out n == out + word (24 * n)) = true := by simp [placeAt]
  have tail (g : Nat → Word) (g9 : g 9 = E.vec) (g2 : g 2 = E.sp)
      (g13 : g 13 = out + word (24 * n)) (hold : EvalHold E g) :
      CheckedArrives p ⟨Piece.dup.base + 140#64, g, m⟩ fun t => t.mem = m ∧
      EvalHold E t.regs ∧ Regs [] t.regs ∧ t.pc = growEntry ∧ t.regs 1 = evalEntry + 4752 ∧
      t.regs 10 = E.vec ∧ t.regs 11 = placeAt out n ∧ t.regs 12 = E.sp + 648#64 := by
    refine enterPiece .dup 140 whole (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 1 code ex whole [g2, g9, g13]
    exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), by simp [Regs],
      by dsimp only; decide, rfl, rfl, rfl, rfl⟩
  by_cases none : len = 0
  · simp only [dupTest, none, ↓reduceIte] at pcE
    subst pcE
    refine enterPiece .late 18 whole (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 2 code ex whole [last, stop, same, bne]
    exact tail _ r9 r2 stop (hold.keep (by simp [evalKept, put_apply]))
  · simp only [dupTest, none, ↓reduceIte] at pcE
    subst pcE
    refine enterPiece .dup 132 whole (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 1 code ex whole [last, stop, same]
    exact tail _ r9 r2 stop hold

/-- After it the temporary vector is released. -/
private theorem dupAfter (null : len = 0 ↔ ptr = 0) (hold : EvalHold E r)
    (room : Room p 65776 1744 0 E.sp)
    (at_ : Appending p E out cap (n + 1) (E.sp + 648#64) ptr len m) :
    CheckedArrives p ⟨evalEntry + 4752, r, m⟩ fun t =>
      t.mem = m ∧ Releasing E (evalEntry + 4764) ptr len t := by
  obtain ⟨r2, -⟩ := hold.all
  have source := at_.source
  refine enterPiece .dup 152 at_.linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  by_cases none : len = 0
  · have zero := null.mp none
    rv_steps 2 code ex room [r2, source, zero, bne, beq_self_eq_true]
    refine ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), ?_⟩
    simp only [none, ↓reduceIte]
    decide
  · have some : (ptr == 0#64) = false := by simpa using fun eq => none (null.mpr eq)
    rv_steps 1 code ex room [r2, source, some, bne] 164
    refine ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), ?_⟩
    simp only [none, ↓reduceIte]
    exact ⟨by decide, rfl⟩

/-- The code of DUP adds the copy. -/
theorem dupAppend (short : len ≤ 520) (null : len = 0 ↔ ptr = 0) (room : Room p 65776 1744 0 E.sp)
    (site : DupSite E (placeAt out n) (out + word (24 * cap)) len u) :
    AppendCode p E out cap n (E.sp + 648#64) ptr len u (evalEntry + 11408) (evalEntry + 11458)
      (evalEntry + 4752) [] [] [(26, placeAt out n), (20, word len)]
      [(26, placeAt out n), (8, word len), (25, ptr)] []
      (Releasing E (evalEntry + 4764) ptr len) := by
  refine ⟨by decide, by simp [saved], fun words ranges => dupClear site words ranges short,
    fun r m linked => dupTaken linked, fun r m b words ranges _ hold regs block byte =>
      dupStored short null words ranges hold regs block byte,
    fun r m b long words ranges first stop hold regs block =>
      dupLast (by omega) hold words ranges first stop regs block, fun full words => ?_,
    fun r m out cap words hold _ => dupAfter null hold room words⟩
  subst full
  exact dupFull site words

end BtcLean.Impl.ISA.RV64.CoreEval
