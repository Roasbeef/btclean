import BtcLean.Impl.ISA.RV64.CoreEvalDupPushCode

/-!
  # The code of the hash opcodes that adds the digest on RV64

  The vector with the digest is in the frame. It has twenty or 32 bytes, so
  its copy always needs a block and memmove.

  Checked claims:
  * `hashAppend`: the code does all steps that add an element. It ends before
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
  {cap n l : Nat} {u : State}

/-- The new header is cleared and the block is requested. -/
private theorem hashNew (wide : l = 20 ∨ l = 32) (hold : EvalHold E r) (r8 : r 8 = placeAt out n)
    (at_ : Appending p E out cap n (E.sp + 816#64) ptr l m)
    (ranges : AppendRoom p E out cap n (E.sp + 816#64)) :
    CheckedArrives p ⟨evalEntry + 1852, r, m⟩ fun t =>
      Changes ((placeAt out n, 24) :: spots E.sp []) m t.mem ∧ EvalHold E t.regs ∧
      Regs [(8, placeAt out n), (20, word l)] t.regs ∧ t.pc = (HeapService.new).base ∧
      t.regs 1 = evalEntry + 1912 ∧ t.regs 10 = word l := by
  obtain ⟨r2, r3, r4, r9, -⟩ := hold.all
  have whole := at_.linked
  have room := ranges.room
  have stop := at_.stop
  have source := at_.source
  have end_ := at_.sourceEnd
  replace end_ : readLE m (E.sp + 824#64) 8 = ptr + word l := by
    rwa [BitVec.add_assoc] at end_
  have differ : (out + word (24 * cap) == placeAt out n) = false := by
    simpa using Ne.symm ranges.some
  have away : DisjointRead (placeAt out n) 24 (E.sp - BitVec.ofNat 64 65776) 67520 :=
    ranges.frame.symm.reads
  have w8 := field_access ranges.write ranges.even 8#64 8 (by decide) (by decide)
  have w16 := field_access ranges.write ranges.even 16#64 8 (by decide) (by decide)
  have w0 := first_access ranges.write ranges.even 8 (by decide) (by decide)
  have v16 := field_access ranges.vecRead ranges.vecEven 16#64 8 (by decide) (by decide)
  have some : (ptr + word l == ptr) = false := X86.Counts.differ ptr (by omega) (by omega)
  have signed := signedNonneg (n := l) (by omega)
  refine enterPiece .hash 222 whole (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 7 code ex room [r2, r9, r8, stop, source, end_, differ, some, signed, bne,
    X86.Counts.distance, X86.Counts.span, StackReads.beyond away, StackReads.beyondTop away,
    decide_true]
  exact ⟨_, .refl, by rv_objects, hold.keep (by simp [evalKept, put_apply]),
    by simp [Regs, put_apply, r8, word], by dsimp only [HeapService.base]; decide, rfl, rfl⟩

/-- The header receives the block, and memmove is called. -/
private theorem hashStored (wide : l = 20 ∨ l = 32) (hold : EvalHold E r)
    (regs : Regs [(8, placeAt out n), (20, word l)] r) (r15 : r 15 = b)
    (at_ : Appending p E out cap n (E.sp + 816#64) ptr l m)
    (ranges : AppendRoom p E out cap n (E.sp + 816#64)) :
    CheckedArrives p ⟨evalEntry + 1912 + 2#64, r, m⟩ fun t =>
      Changes [(placeAt out n, 24)] m t.mem ∧ readLE t.mem (placeAt out n) 8 = b ∧
      readLE t.mem (placeAt out n + 16#64) 8 = b + word l ∧ EvalHold E t.regs ∧
      Regs [(8, placeAt out n), (20, word l), (25, ptr)] t.regs ∧
      t.pc = (HeapService.move).base ∧ t.regs 1 = evalEntry + 1960 ∧ t.regs 10 = b ∧
      t.regs 11 = ptr ∧ t.regs 12 = word l := by
  obtain ⟨r2, r3, r4, r9, -⟩ := hold.all
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r8, r20, -⟩ := regs
  have whole := at_.linked
  have room := ranges.room
  have source := at_.source
  have end_ := at_.sourceEnd
  replace end_ : readLE m (E.sp + 824#64) 8 = ptr + word l := by
    rwa [BitVec.add_assoc] at end_
  have away : DisjointRead (placeAt out n) 24 (E.sp - BitVec.ofNat 64 65776) 67520 :=
    ranges.frame.symm.reads
  have w8 := field_access ranges.write ranges.even 8#64 8 (by decide) (by decide)
  have w16 := field_access ranges.write ranges.even 16#64 8 (by decide) (by decide)
  have w0 := first_access ranges.write ranges.even 8 (by decide) (by decide)
  rw [show evalEntry + 1912 + 2#64 = Piece.hash.base + 284#64 by decide]
  refine enterPiece .hash 284 whole rfl fun code ex => ?_
  simp only [Piece.image] at code ex
  have over : (BitVec.toInt 1#64 < BitVec.toInt (word l)) = True :=
    eq_true (by rcases wide with rfl | rfl <;> decide)
  rv_steps 5 code ex room [r2, r8, r15, r20, source, end_, over, decide_true,
    BitVec.add_comm (word l) b, X86.Counts.distance, X86.Counts.span,
    StackReads.beyond away, StackReads.beyondTop away]
  refine ⟨_, .refl, by rv_objects, ?_, X86.StackReads.eight _ _ _,
    hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply, r8, word],
    by dsimp only [HeapService.base]; decide, rfl, rfl, rfl, rfl⟩
  exact (X86.StackReads.topSkips _ (by decide)).trans
    ((X86.StackReads.topSkips _ (by decide)).trans (X86.StackReads.eight _ _ _))

/-- memmove has filled the new block. The end of the contents and the new end
of the stack are stored. -/
private theorem hashCopied (wide : l = 20 ∨ l = 32) (hold : EvalHold E r)
    (at_ : Appending p E out cap n (E.sp + 816#64) ptr l m)
    (ranges : AppendRoom p E out cap n (E.sp + 816#64))
    (first : readLE m (placeAt out n) 8 = b)
    (stop : readLE m (placeAt out n + 16#64) 8 = b + word l)
    (regs : Regs [(8, placeAt out n), (20, word l), (25, ptr)] r) (r10 : r 10 = b) :
    CheckedArrives p ⟨evalEntry + 1960, r, m⟩ fun t =>
      Changes [(placeAt out n, 24), (E.vec + 8#64, 8)] m t.mem ∧
        Written E (placeAt out n) b l t.mem ∧ Releasing E (evalEntry + 1974) ptr l t := by
  obtain ⟨r2, r3, r4, r9, -⟩ := hold.all
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r8, r20, r25, -⟩ := regs
  have last := at_.last
  have w8 := field_access ranges.write ranges.even 8#64 8 (by decide) (by decide)
  have v8 := field_access ranges.vecRead ranges.vecEven 8#64 8 (by decide) (by decide)
  have x8 := field_access ranges.vecWrite ranges.vecEven 8#64 8 (by decide) (by decide)
  refine enterPiece .hash 330 at_.linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 2 code ex ranges [r9, r8, r20, r10, last] 344
  obtain ⟨keep, done⟩ := Appending.written ranges first stop rfl
  refine ⟨_, .refl, keep, done, hold.keep (by simp [evalKept, put_apply]), ?_⟩
  rw [ite_eq_right (by omega)]
  exact ⟨by dsimp only; decide, r25⟩

/-- operator new returns the block. -/
private theorem hashTaken (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 1912, r, m⟩ fun t =>
      t = ⟨evalEntry + 1912 + 2#64, Btcd.RiscV.put r 15 (r 10), m⟩ := by
  refine enterPiece .hash 282 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rw [show evalEntry + 1912 + 2#64 = Piece.hash.base + 284 by decide]
  rv_steps 1 code ex linked [] 284
  exact ⟨_, .refl, rfl⟩

/-- A full stack goes to the growing insertion. -/
private theorem hashFull (hold : EvalHold E r) (r8 : r 8 = placeAt out n)
    (at_ : Appending p E out n n (E.sp + 816#64) ptr l m) (read : Span p.readable E.vec 24)
    (even : E.vec.toNat % 8 = 0) :
    CheckedArrives p ⟨evalEntry + 1852, r, m⟩ fun t => t.mem = m ∧ EvalHold E t.regs ∧
      Regs [] t.regs ∧ t.pc = growEntry ∧ t.regs 1 = evalEntry + 11732 ∧ t.regs 10 = E.vec ∧
      t.regs 11 = placeAt out n ∧ t.regs 12 = E.sp + 816#64 := by
  obtain ⟨r2, r3, r4, r9, -⟩ := hold.all
  have whole := at_.linked
  have stop := at_.stop
  have same : (out + word (24 * n) == placeAt out n) = true := by simp [placeAt]
  have v16 := field_access read even 16#64 8 (by decide) (by decide)
  refine enterPiece .hash 222 whole (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 2 code ex whole [r9, r8, stop, same, bne]
  refine enterPiece .mid 1342 whole (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex whole [r2, r9, r8]
  exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), by simp [Regs],
    by dsimp only; decide, rfl, rfl, rfl, rfl⟩

/-- After it the temporary vector is released. -/
private theorem hashAfter (wide : l = 20 ∨ l = 32) (some : ptr ≠ 0) (hold : EvalHold E r)
    (room : Room p 65776 1744 0 E.sp)
    (at_ : Appending p E out cap (n + 1) (E.sp + 816#64) ptr l m) :
    CheckedArrives p ⟨evalEntry + 11732, r, m⟩ fun t =>
      t.mem = m ∧ Releasing E (evalEntry + 1974) ptr l t := by
  obtain ⟨r2, -⟩ := hold.all
  have source := at_.source
  have null : (ptr == 0#64) = false := by simpa using some
  refine enterPiece .mid 1352 at_.linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 2 code ex room [r2, source, null, bne]
  refine ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), ?_⟩
  rw [ite_eq_right (by omega)]
  exact ⟨by dsimp only; decide, rfl⟩

/-- The code adds the digest. -/
theorem hashAppend (wide : l = 20 ∨ l = 32) (some : ptr ≠ 0) (hold : EvalHold E u.regs)
    (pc : u.pc = evalEntry + 1852) (r8 : u.regs 8 = placeAt out n)
    (room : Room p 65776 1744 0 E.sp)
    (read : Span p.readable E.vec 24) (even : E.vec.toNat % 8 = 0) :
    AppendCode p E out cap n (E.sp + 816#64) ptr l u (evalEntry + 1912) (evalEntry + 1960)
      (evalEntry + 11732) [] [] [(8, placeAt out n), (20, word l)]
      [(8, placeAt out n), (20, word l), (25, ptr)] [] (Releasing E (evalEntry + 1974) ptr l) := by
  obtain ⟨pcU, r, m⟩ := u
  subst pc
  refine ⟨by decide, by simp [saved], fun words ranges => ?_,
    fun r m linked => hashTaken linked, fun r m b words ranges _ hold regs block _ => by
      simp only [show ¬l ≤ 1 by omega, ite_false]
      exact hashStored wide hold regs block words ranges,
    fun r m b _ words ranges first stop hold regs block =>
      hashCopied wide hold words ranges first stop regs block, fun full words => ?_,
    fun r m out cap words hold _ => hashAfter wide some hold room words⟩
  · obtain ⟨t, path, keep, holdT, regsT, rest⟩ := hashNew wide hold r8 words ranges
    exact ⟨t, path, keep, by simp [Cells], holdT, regsT, by
      rwa [ite_eq_right (show ¬l = 0 by omega)]⟩
  · subst full
    exact hashFull hold r8 words read even

end BtcLean.Impl.ISA.RV64.CoreEval
