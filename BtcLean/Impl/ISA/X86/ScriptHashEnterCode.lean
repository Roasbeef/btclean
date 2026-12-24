import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.ScriptHashStage

/-!
  # The prologue of x86-64 VerifyScript

  The prologue saves the arguments, chooses the witness, sets the status to
  "unknown error" and prepares the first EvalScript call.

  Checked claims:
  * Every argument is in its slot, both stacks are empty and the arguments
    of the first call are in place.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked evalEntry)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp guard err back wit flags sig checker : Word}
  {r : Nat → Word} {f : Flags}

/-- The arguments of an EvalScript call in registers. -/
def CallRegs (sp script checker flags exec : Word) (t : State) : Prop :=
  t.regs 7 = sp + 112#64 ∧ t.regs 6 = script ∧ t.regs 2 = (flags.truncate 32).zeroExtend 64 ∧
  t.regs 1 = checker ∧ t.regs 8 = 0 ∧ t.regs 9 = exec

/-- The slots after the first stores. -/
def openedCells (r : Nat → Word) (guard back : Word) : List (Word × Nat × Word) :=
  [(72#64, 8, r 7), (56#64, 8, r 6), (80#64, 8, r 2),
    (88#64, 4, ((r 1).truncate 32).zeroExtend 64), (64#64, 8, r 8), (696#64, 8, guard),
    (712#64, 8, r 3), (720#64, 8, r 12), (728#64, 8, r 13), (736#64, 8, r 14),
    (744#64, 8, r 15), (752#64, 8, r 5), (760#64, 8, back)]

/-- The registers and arguments are stored. -/
theorem enterSave (linked : Linked p m) (room : StackRoom p 67648 768 0 sp)
    (top : r 4 = sp + 760#64) (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 67648) (67648 + 768) (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 760#64) 8 = back) :
    CheckedArrives p ⟨verifyEntry, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 76 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 752#64 ∧
      t.regs 15 = r 9 ∧ Changes (spots sp [(0#64, 760)]) m t.mem ∧
      Cells t.mem sp (openedCells r guard back)) := by
  have ex := (linkedPiece linked .start).2
  replace linked := (linkedPiece linked .start).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry = Piece.start.base + 0 by decide]
  x86_steps 13 linked ex room [top, StackReads.foreign away, canary] 76
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, rfl, rfl, rfl,
    by dsimp only; spot_changes, ?_⟩
  simp only [Cells, openedCells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  stack_reads
  simp only [link, and_self]

/-- The witness pointer is used as given and the status is set. -/
theorem enterWitness (linked : Linked p m) (room : StackRoom p 67648 768 0 sp)
    (frame : r 5 = sp + 752#64) (r15 : r 15 = err) (ready : readLE m witnessGuard 1 = 1)
    (can : UserSpan p.readable witnessGuard 1) (witness : readLE m (sp + 80#64) 8 = wit)
    (some : wit ≠ 0) (own : UserSpan p.writable err 4) (errSome : err ≠ 0) :
    CheckedArrives p ⟨verifyEntry + 76, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 131 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 5 = sp + 752#64 ∧
      t.regs 15 = err ∧ t.mem = storeLE 4 (storeLE 8 m (sp + 80#64) wit) err 1) := by
  have ex := (linkedPiece linked .start).2
  replace linked := (linkedPiece linked .start).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 76 = Piece.start.base + 76 by decide]
  rw [show witnessGuard = Piece.start.base + 7994136#64 by decide] at ready can
  have set_ : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 8 1#64))) == 0#64) = false := by decide
  have here_ : (wit == 0#64) = false := by simpa using some
  have there : (err == 0#64) = false := by simpa using errSome
  x86_steps 1 linked ex linked [ready, set_, Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  x86_norm [frame, r15, witness, here_, there, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    put_apply, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, one_ne_zero]
  refine ⟨room.load _ 8 (by decide), trivial, trivial, ?_⟩
  refine ⟨room.store _ 8 (by decide), (store_next linked ex (room.store _ 8 (by decide))
    fun linked => ?_).2⟩
  x86_steps 1 linked ex room [frame, r15, there, Bool.false_eq_true, ↓reduceIte] 131
  x86_block linked 131
  x86_norm [r15]
  refine ⟨own, (store_next linked ex own fun linked => ?_).2⟩
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, r15, rfl⟩

/-- One byte of the flags is loaded. -/
private theorem lowByte (m : Memory) (a : Word) :
    readLE m a 1 = ((readLE m a 4).truncate 8).zeroExtend 64 := by
  rw [Btcd.RiscV.readByte]
  simp only [readLE]
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]
  generalize m a = x, m (a + BitVec.ofNat 64 1) = y, m (a + BitVec.ofNat 64 2) = z,
    m (a + BitVec.ofNat 64 3) = w
  bv_decide

/-- The test of a bit in this byte. -/
private theorem bitTest (x : Word) : (BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.signExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 8 x)) &&&
      32#8))) == 0#64) = (x &&& 32#64 == 0) := by
  bv_decide

/-- The variables of the first call. -/
def firstCells (sp err : Word) : List (Word × Nat × Word) :=
  [(48#64, 8, sp + 112#64), (112#64, 8, 0), (120#64, 8, 0), (128#64, 8, 0), (144#64, 8, 0),
    (152#64, 8, 0), (160#64, 8, 0), (18446744073709551600#64, 8, err),
    (18446744073709551592#64, 8, verifyEntry + 324)]

/-- The first EvalScript call is prepared. -/
theorem enterFirst (linked : Linked p m) (room : StackRoom p 67648 768 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 752#64) (r15 : r 15 = err)
    (vals : Cells m sp [(72#64, 8, sig), (64#64, 8, checker), (88#64, 4, flags)])
    (free : flags &&& 32#64 = 0) :
    CheckedArrives p ⟨verifyEntry + 131, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry ∧ t.fsBase = fs ∧ t.regs 4 = sp + 18446744073709551592#64 ∧
      t.regs 5 = sp + 752#64 ∧ t.regs 15 = err ∧
      CallRegs sp sig checker flags (sp + 304#64) t ∧
      Changes (spots sp [(18446744073709551592#64, 16), (48#64, 8), (112#64, 24), (144#64, 24),
        (304#64, 128)]) m t.mem ∧ Cells t.mem sp (firstCells sp err)) := by
  have ex := (linkedPiece linked .start).2
  replace linked := (linkedPiece linked .start).1
  simp only [Piece.image] at linked ex
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at vals
  obtain ⟨v72, v64, v88⟩ := vals
  rw [show verifyEntry + 131 = Piece.start.base + 131 by decide]
  have low : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 8 (readLE m (sp + 88#64) 1) &&& 32#8))) == 0#64) = true := by
    rw [lowByte, v88, bitTest, free]
    rfl
  x86_steps 1 linked ex room [top, frame, r15, low, ↓reduceIte]
  x86_steps 16 linked ex room [top, frame, r15, v72, v64, v88]
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, r15,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by dsimp only; spot_changes, ?_⟩
  simp only [Cells, firstCells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  stack_reads
  simp only [true_and]
  decide

end BtcLean.Impl.ISA.X86.ScriptHash
