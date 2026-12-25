import BtcLean.Impl.ISA.X86.InterpreterEnterCode

/-!
  # The last part of the prologue of EvalScript on x86-64

  The function writes a first status and two fields of the execution data. It
  then sets the counters and the pointers that the loop passes to the script
  reader.

  Checked claims:
  * A nonempty script reaches the top of the loop with all local variables.
  * Outside the frame only the status and the execution data change.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp err exec flags data stop : Word} {r : Nat → Word}
  {f : Flags}

/-- The local variables that the last part sets. -/
def localCells (sp : Word) : List (Word × Nat × Word) :=
  [(96#64, 4, 0), (100#64, 4, 0), (108#64, 4, 0), (112#64, 4, 4294967295#64),
    (120#64, 8, sp + 184#64), (128#64, 8, sp + 180#64), (136#64, 8, sp + 288#64)]

/-- The two variables for minimal pushes, which are off. -/
def plainCells : List (Word × Nat × Word) := [(68#64, 4, 0), (67#64, 1, 0)]

/-- The slots of the variables that the last part sets. -/
def localSlots : List (Word × Nat) := [(96#64, 8), (108#64, 8), (120#64, 24)]

variable {heap : Memory} {os : List (Word × Nat)} {k : Nat} {v : Word}

/-- The last part of the prologue writes the status and two fields of the
execution data: the flag for the position of the last OP_CODESEPARATOR and
the position itself. -/
def statusRanges (err exec sp : Word) : List (Word × Nat) :=
  (err, 4) :: (exec + 33#64, 1) :: (exec + 36#64, 4) :: spots sp [(67#64, 5)]

/-- One more store to a slot for minimal pushes. -/
theorem statusSlot (h : Changes (statusRanges err exec sp) m heap) (o : Word)
    (fit : ∃ r ∈ [((67#64 : Word), 5)], (o - r.1).toNat + k ≤ r.2) :
    Changes (statusRanges err exec sp) m (storeLE k heap (sp + o) v) := by
  obtain ⟨r, mem, fits⟩ := fit
  exact h.trans (.behind (.behind (.behind (StackBlock.spotStore mem fits heap v))))

/-- One more store of the flag. -/
theorem statusFlag (h : Changes (statusRanges err exec sp) m heap) :
    Changes (statusRanges err exec sp) m (storeLE 1 heap (exec + 33#64) v) :=
  h.trans (.store (base := exec + 33#64) (size := 1) (off := 0) (by simp [statusRanges]) (by decide)
    (by simp) heap v)

/-- One more store of the position. -/
theorem statusPlace (h : Changes (statusRanges err exec sp) m heap) :
    Changes (statusRanges err exec sp) m (storeLE 4 heap (exec + 36#64) v) :=
  h.trans (.store (base := exec + 36#64) (size := 4) (off := 0) (by simp [statusRanges]) (by decide)
    (by simp) heap v)

/-- The status and the execution data are written. -/
theorem enterStatus (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (errAt : readLE m (sp + 152#64) 8 = err)
    (execAt : readLE m (sp + 80#64) 8 = exec) (flagsAt : readLE m (sp + 104#64) 4 = flags)
    (plain : flags &&& 64#64 = 0) (first : readLE m (sp + 88#64) 8 = data)
    (last : readLE m (sp + 144#64) 8 = stop) (some : data.toNat < stop.toNat)
    (errWrite : UserSpan p.writable err 4) (execWrite : UserSpan p.writable exec 40)
    (errAway : DisjointRead err 4 (sp - BitVec.ofNat 64 65760) (65760 + 1856))
    (execAway : DisjointRead exec 40 (sp - BitVec.ofNat 64 65760) (65760 + 1856)) :
    CheckedArrives p ⟨evalEntry + 335, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 408 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ Changes (statusRanges err exec sp) m t.mem ∧
      readLE t.mem (exec + 33#64) 1 = 1 ∧ readLE t.mem (exec + 36#64) 4 = 4294967295#64 ∧
      Cells t.mem sp plainCells) := by
  have ex := (linked.piece .start).2
  replace linked := (linked.piece .start).1
  simp only [Piece.image] at linked ex
  have w36 := execWrite.field 36 4 (by decide)
  have w33 := execWrite.field 33 1 (by decide)
  rw [show evalEntry + 335 = Piece.start.base + 335 by decide]
  x86_steps 1 linked ex room [frame, errAt, last]
  x86_steps 5 linked ex room [frame, execAt, flagsAt, first, last, StackReads.beyondTop errAway,
    StackReads.beyond execAway, some, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have bit : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 flags) &&& 64#64)) = 0 := by
    clear flagsAt
    bv_decide
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl, ?_, ?_,
    ?_, List.forall_mem_cons.mpr ⟨?_, List.forall_mem_singleton.mpr ?_⟩⟩
  · refine statusFlag (statusPlace ?_)
    refine statusSlot (statusSlot ?_ _ (by decide)) _ (by decide)
    exact .store List.mem_cons_self (off := 0) (by decide) (by simp) _ _
  · rw [StackReads.one]
    decide
  · simp (disch := decide) only [StackReads.skip, StackReads.four]
    decide
  · simp (disch := decide) only [StackReads.skip, StackReads.four,
      StackReads.beyond execAway, bit]
    rfl
  · simp (disch := decide) only [StackReads.one, StackReads.beyond execAway, bit]
    rfl

/-- The counters and the pointers for the script reader are set. -/
theorem enterLocals (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) :
    CheckedArrives p ⟨evalEntry + 408, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 490 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ Changes (spots sp localSlots) m t.mem ∧
      Cells t.mem sp (localCells sp)) := by
  have ex := (linked.piece .start).2
  replace linked := (linked.piece .start).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 408 = Piece.start.base + 408 by decide]
  x86_steps 7 linked ex room [frame] 490
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl,
    by dsimp only; spot_changes, ?_⟩
  simp only [Cells, localCells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  stack_reads
  decide

end BtcLean.Impl.ISA.X86.Interpreter
