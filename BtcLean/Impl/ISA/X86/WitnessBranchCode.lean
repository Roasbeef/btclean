import BtcLean.Impl.ISA.X86.ScriptHashExitCode
import BtcLean.Impl.ISA.X86.ScriptHashTestCode
import BtcLean.Impl.ISA.X86.StackResizeCode
import BtcLean.Impl.ISA.X86.WitnessProgramPieces

/-!
  # The witness branch in the code of VerifyScript on x86-64

  If the locking script is a witness program, the unlocking script must be
  empty. VerifyScript then runs the program, keeps one element of the stack
  and goes on with the tests after the scripts.

  Checked claims:
  * The arguments of VerifyWitnessProgram and of the resize are in place.
  * Both failures lead to the common exit with the result false.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp err sig out stop end_ out' stop' end' w : Word}
  {wit checker flags version new size : Word} {n l : Nat} {r : Nat → Word} {f : Flags}
  {bits : BitVec 8}

private def failRaw := isa_region coreAMD64VerifyScript 1751 40

/-- The way to the common exit after a failed witness program. -/
def failCode := failRaw.val

/-- The offset of this part. -/
def failBase : Word := verifyEntry + 1751

/-- It is mapped and executable. -/
theorem linkedFail (h : Linked p m) :
    Mapped failBase failCode m ∧ UserSpan p.executable failBase failCode.size := by
  have eq : failCode = region coreAMD64VerifyScript 1751 40 := failRaw.property
  rw [eq]
  refine ⟨region_mapped (h .verify).1 _ _, ?_⟩
  rw [region_size (by decide +kernel)]
  exact (h .verify).2.field 1751 40 (by decide +kernel)

/-- The size field of a script of `n` bytes. -/
def SizeField (n : Nat) (size : Word) : Prop := (size = word n ∧ n ≤ 28) ∨ size = word (n + 29)

/-- With the witness flag the test for a witness program follows. -/
theorem testWitness (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (cell : readLE m (sp + 88#64) 4 = flags)
    (on : witnessFlag flags ≠ 0) :
    CheckedArrives p ⟨verifyEntry + 950, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 1791 ∧ t.fsBase = fs ∧ Kept r t ∧
      (∀ j ∈ [3, 12, 13], t.regs j = r j) ∧
      Changes (spots sp [(32#64, 4), (176#64, 24)]) m t.mem ∧
      Cells t.mem sp [(32#64, 4, witnessFlag flags), (176#64, 8, 0)]) := by
  have ex := (linkedPiece linked .top).2
  replace linked := (linkedPiece linked .top).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 950 = Piece.top.base + 77 by decide]
  have stored : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 flags))) &&& 2048#64)) = witnessFlag flags := by
    simp only [witnessFlag]
    bv_decide
  have test : (witnessFlag flags == 0#64) = false := by simpa using on
  x86_steps 3 linked ex room [frame, cell, stored]
  x86_steps 1 linked ex room [frame, cell, stored, test, Bool.not_false, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩,
    by simp [put_apply], by dsimp only; spot_changes, ?_⟩
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  stack_reads
  exact ⟨by simp only [witnessFlag]; bv_decide, trivial⟩

/-- The call of IsWitnessProgram with all its arguments. -/
theorem matchCall {lock : Word} (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 752#64) (cell : readLE m (sp + 56#64) 8 = lock) :
    CheckedArrives p ⟨verifyEntry + 1791, r, f, m, fs⟩ (fun t =>
      Calling sp fs r (storeLE 8 m (sp + 16#64) (sp + 176#64)) programEntry (verifyEntry + 1827)
        t ∧ t.regs 7 = lock ∧ t.regs 6 = sp + 108#64 ∧ t.regs 2 = sp + 176#64) := by
  have ex := (linkedPiece linked .program).2
  replace linked := (linkedPiece linked .program).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1791 = Piece.program.base + 0 by decide]
  x86_steps 2 linked ex room [top, frame, cell]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl,
    rfl, rfl⟩

/-- There is a witness program. The size of the unlocking script is tested. -/
theorem programFound (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (value : r 0 = 1#64) (cell : readLE m (sp + 72#64) 8 = sig)
    (read : UserSpan p.readable (sig + 28#64) 4) (away : Apart (sp + 8#64, 1) (sig + 28#64, 4))
    (field : readLE m (sig + 28#64) 4 = size) (kind : SizeField n size) (small : n ≤ 1048576) :
    CheckedArrives p ⟨verifyEntry + 1827, r, f, m, fs⟩ (fun t =>
      t.pc = (if n = 0 then verifyEntry + 1956 else verifyEntry + 1864) ∧ t.fsBase = fs ∧
      Kept r t ∧ (∀ j ∈ [3, 12, 13], t.regs j = r j) ∧ t.mem = storeLE 1 m (sp + 8#64) 1) := by
  have ex := (linkedPiece linked .program).2
  replace linked := (linkedPiece linked .program).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1827 = Piece.program.base + 36 by decide]
  have field' : readLE (storeLE 1 m (sp + 8#64) 1#64) (sig + 28#64) 4 = size :=
    (away.reads.read_store _ _).trans field
  x86_steps 1 linked ex room [frame, value]
  have low : BitVec.truncate 8 1#64 = 1#8 := rfl
  have one : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 1#8)) == 0#64) =
      false := by decide
  x86_steps 1 linked ex room [frame, value, low, one, Bool.false_eq_true, ↓reduceIte]
  have none : (word n == 0#64) = decide (n = 0) := Counts.same (k := 0) (by omega) (by decide)
  have low := Counts.low (n := n) (by omega)
  rcases kind with ⟨rfl, inline⟩ | rfl
  · x86_steps 1 linked ex room [frame, cell, field', low, Counts.low28,
      Counts.value (show n < 2 ^ 64 by omega), Counts.inline (show n < 2 ^ 64 by omega), inline,
      decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, none]
    by_cases empty : n = 0
    · simp only [empty, decide_true, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩,
        by simp [put_apply], rfl⟩
    · simp only [empty, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩,
        by simp [put_apply], rfl⟩
  · x86_steps 1 linked ex room [frame, cell, field', Counts.low (n := n + 29) (by omega),
      Counts.low28, Counts.value (show n + 29 < 2 ^ 64 by omega),
      Counts.inline (show n + 29 < 2 ^ 64 by omega), Counts.biased, Bool.not_false,
      ↓reduceIte, Counts.unbias, low, none]
    by_cases empty : n = 0
    · simp only [empty, decide_true, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩,
        by simp [put_apply], rfl⟩
    · simp only [empty, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩,
        by simp [put_apply], rfl⟩

/-- The unlocking script is not empty. -/
theorem malleatedExit (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (r15 : r 15 = err) (some : err ≠ 0)
    (own : UserSpan p.writable err 4) (copy : Bounds m sp 144#64 out' stop' end') :
    CheckedArrives p ⟨verifyEntry + 1864, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 1629 ∧ t.fsBase = fs ∧ Kept r t ∧ t.regs 14 = out' ∧
      t.regs 13 = r 13 ∧ t.regs 3 = r 3 ∧
      t.mem = storeLE 4 (storeLE 8 (storeLE 8 m (sp + 56#64) stop') (sp + 40#64) end') err
        40#64) := by
  have ex := (linkedPiece linked .program).2
  replace linked := (linkedPiece linked .program).1
  obtain ⟨c0, c1, c2⟩ := copy
  simp only [BitVec.reduceAdd] at c1 c2
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1864 = Piece.program.base + 73 by decide]
  x86_steps 3 linked ex room [frame, r15, c0, c1, c2, present some, Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  x86_norm [r15]
  refine ⟨own, (store_next linked ex own fun linked => ?_).2⟩
  x86_steps 1 linked ex room []
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl,
    rfl, rfl⟩

/-- The witness program has failed. The status is set. -/
theorem failedProgram (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (copy : Bounds m sp 144#64 out' stop' end') :
    CheckedArrives p ⟨verifyEntry + 1751, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 1629 ∧ t.fsBase = fs ∧ Kept r t ∧ t.regs 14 = out' ∧
      t.regs 13 = r 13 ∧ t.regs 3 = r 3 ∧
      t.mem = storeLE 8 (storeLE 8 m (sp + 56#64) stop') (sp + 40#64) end') := by
  have ex := (linkedFail linked).2
  replace linked := (linkedFail linked).1
  obtain ⟨c0, c1, c2⟩ := copy
  simp only [BitVec.reduceAdd] at c1 c2
  rw [show verifyEntry + 1751 = failBase + 0 by decide]
  x86_steps 3 linked ex room [frame, c0, c1, c2]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl,
    rfl, rfl⟩

/-- The low byte of an argument that was pushed. -/
theorem pushedByte {a v : Word} :
    (readLE (storeLE 8 m a v) a 4).truncate 8 = v.truncate 8 := by
  have addr (i : Nat) : a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]
  bv_decide

/-- The last argument of VerifyWitnessProgram is on the stack. -/
def pushedFalse (m : Memory) (sp : Word) : Memory := storeLE 8 m (sp + 18446744073709551600#64) 0

/-- The call of VerifyWitnessProgram. -/
theorem witnessCall (linked : Linked p m) (room : StackRoom p 68560 768 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 752#64) (r15 : r 15 = err)
    (cells : Cells m sp [(16#64, 8, sp + 176#64), (64#64, 8, checker), (80#64, 8, wit),
      (88#64, 4, flags), (108#64, 4, version)]) :
    CheckedArrives p ⟨verifyEntry + 1956, r, f, m, fs⟩ (fun t =>
      Calling (sp + 18446744073709551600#64) fs r (pushedFalse m sp)
        Witness.programEntry (verifyEntry + 2003) t ∧ t.regs 7 = wit ∧
      t.regs 6 = (version.truncate 32).zeroExtend 64 ∧ t.regs 2 = sp + 176#64 ∧
      t.regs 1 = (flags.truncate 32).zeroExtend 64 ∧ t.regs 8 = checker ∧ t.regs 9 = err) := by
  have ex := (linkedPiece linked .program).2
  replace linked := (linkedPiece linked .program).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1956 = Piece.program.base + 165 by decide]
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at cells
  obtain ⟨c0, c1, c2, c3, c4⟩ := cells
  x86_steps 2 linked ex room [top, frame, r15, c0, c1, c2, c3, c4]
  have link : sp + 18446744073709551600#64 - 8 = sp + 18446744073709551592#64 := by
    rw [linkSlot_eq, BitVec.add_assoc]
    rfl
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [link]; rfl,
    by rw [link]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The low byte of the verdict of the program. -/
theorem witnessReturn (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (top : r 4 = sp + 18446744073709551600#64) (frame : r 5 = sp + 752#64)
    (value : (r 0).truncate 8 = bits) (kind : bits = 0 ∨ bits = 1) :
    CheckedArrives p ⟨verifyEntry + 2003, r, f, m, fs⟩ (fun t =>
      t.pc = (if bits = 0 then verifyEntry + 1751 else verifyEntry + 2020) ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ (∀ j ∈ [3, 5, 12, 13, 15], t.regs j = r j) ∧
      t.mem = storeLE 1 m (sp + 8#64) (r 0)) := by
  have ex := (linkedPiece linked .program).2
  replace linked := (linkedPiece linked .program).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2003 = Piece.program.base + 212 by decide]
  x86_steps 1 linked ex room [top, frame, value]
  rcases kind with rfl | rfl
  · x86_steps 1 linked ex room [top, frame, value, zeroResult, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl,
      by simp [put_apply], rfl⟩
  · x86_steps 1 linked ex room [top, frame, value, oneResult, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl,
      by simp [put_apply], rfl⟩

/-- The call that cuts the stack to one element. -/
theorem resizeCall (linked : Linked p m) (room : StackRoom p 68560 768 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 752#64) (cell : readLE m (sp + 48#64) 8 = out) :
    CheckedArrives p ⟨verifyEntry + 2020, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m Witness.resizeEntry (verifyEntry + 2037) t ∧ t.regs 7 = out ∧
      t.regs 6 = 1) := by
  have ex := (linkedPiece linked .program).2
  replace linked := (linkedPiece linked .program).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2020 = Piece.program.base + 229 by decide]
  x86_steps 1 linked ex room [top, frame, cell]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩

/-- After it the test for a script hash follows. -/
theorem resizeReturn (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (hash : readLE m (sp + 24#64) 4 = 1) :
    CheckedArrives p ⟨verifyEntry + 2037, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 1465 ∧ t.fsBase = fs ∧ Kept r t ∧ t.regs 12 = r 12 ∧ t.mem = m) := by
  have ex := (linkedPiece linked .program).2
  replace linked := (linkedPiece linked .program).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2037 = Piece.program.base + 246 by decide]
  have one : (!BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 1#64))) == 0#64) = true := by decide
  x86_steps 1 linked ex room [frame, hash, one, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The locking script is not a script hash. The bounds of the stack are
loaded and the witness flag is tested. -/
theorem hashMiss (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (value : (r 0).truncate 8 = 0#8)
    (clean : flags &&& 256#64 = 0) (low : (w.truncate 32).zeroExtend 64 = w)
    (cells : Cells m sp [(32#64, 4, w), (88#64, 4, flags), (112#64, 8, out), (120#64, 8, stop)]) :
    CheckedArrives p ⟨verifyEntry + 1491, r, f, m, fs⟩ (fun t =>
      t.pc = (if w = 0 then verifyEntry + 1035 else verifyEntry + 1543) ∧ t.fsBase = fs ∧
      Kept r t ∧ t.regs 0 = out ∧ t.regs 2 = stop ∧ t.regs 12 = r 12 ∧ t.mem = m) := by
  have ex := (linkedPiece linked .test).2
  replace linked := (linkedPiece linked .test).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1491 = Piece.test.base + 33 by decide]
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at cells
  obtain ⟨c0, c1, c2, c3⟩ := cells
  have test : (!BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 0#8)) == 0#64) =
      false := by decide
  have clean' : flags &&& 256#64 = 0#64 := clean
  have zero : (!BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) == 0#64) = false := by decide
  x86_steps 1 linked ex room [value, test, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex room [frame, c1, clean', zero, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex room [frame, c0, c1, c2, c3, low]
  by_cases off : w = 0#64
  · have test : (w == 0#64) = true := by simpa using off
    rw [test, ite_eq_left rfl, ite_eq_left off]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl,
      rfl, rfl⟩
  · have test : (w == 0#64) = false := by simpa using off
    rw [test, ite_eq_right Bool.false_ne_true, ite_eq_right off]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl,
      rfl, rfl⟩

/-- There was a witness program. The witness is not tested again. -/
theorem witnessUsed (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (had : readLE m (sp + 8#64) 1 = 1) :
    CheckedArrives p ⟨verifyEntry + 1543, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 1035 ∧ t.fsBase = fs ∧ Kept r t ∧ t.regs 0 = r 0 ∧
      t.regs 2 = r 2 ∧ t.regs 12 = r 12 ∧ t.mem = m) := by
  have ex := (linkedPiece linked .test).2
  replace linked := (linkedPiece linked .test).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1543 = Piece.test.base + 85 by decide]
  have test : (1#64 <<< 56 == BitVec.zeroExtend 64 0#8 <<< 56) = false := by decide
  x86_steps 1 linked ex room [frame, had, test, Bool.not_false, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl,
    rfl, rfl⟩

/-- The common exit gives the witness program back. -/
theorem programFree (linked : Linked p m) (room : StackRoom p 68560 768 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 752#64) (some : new ≠ 0) (first : readLE m (sp + 176#64) 8 = new)
    (last : readLE m (sp + 192#64) 8 = new + word l) :
    CheckedArrives p ⟨verifyEntry + 1088, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m (HeapService.delete).base (verifyEntry + 1115) t ∧ t.regs 7 = new ∧
      t.regs 6 = word l) := by
  have ex := (linkedPiece linked .top).2
  replace linked := (linkedPiece linked .top).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1088 = Piece.top.base + 215 by decide]
  have test : (new == 0#64) = false := by simpa using some
  x86_steps 1 linked ex room [frame, first, test, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex room [top, frame, first, last, Counts.distance]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩

/-- The bounds of the copy are ready for the last part. -/
theorem commonLast (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (last : readLE m (sp + 40#64) 8 = end') (r14 : r 14 = out') :
    CheckedArrives p ⟨verifyEntry + 1115, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 645 ∧ t.fsBase = fs ∧ Kept r t ∧ t.regs 14 = out' ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 3 = r 3 ∧
      t.mem = storeLE 8 m (sp + 80#64) (end' - out')) := by
  have ex := (linkedPiece linked .top).2
  replace linked := (linkedPiece linked .top).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1115 = Piece.top.base + 242 by decide]
  x86_steps 2 linked ex room [frame, last, r14]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, r14, rfl,
    rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.ScriptHash
