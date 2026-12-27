import BtcLean.Impl.ISA.X86.FrameState
import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.WitnessScriptPieces

/-!
  # The prologue of x86-64 ExecuteWitnessScript

  The function saves its arguments and asks for a block that holds the
  headers of the script stack.

  Checked claims:
  * Every argument is in its slot.
  * The request is for 24 bytes per row. Without rows there is no request
    and the stack is empty.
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

variable {p : Permissions} {m : Memory} {fs sp guard err back exec src v : Word}
  {r : Nat → Word} {f : Flags} {n : Nat}

/-- A cleared register. -/
theorem zeroLow : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide

/-- The slots after the first stores. -/
def savedCells (r : Nat → Word) (exec err guard back : Word) : List (Word × Nat × Word) :=
  [(0#64, 8, exec), (8#64, 8, r 9), (24#64, 8, err), (32#64, 4, ((r 1).truncate 32).zeroExtend 64),
    (36#64, 4, ((r 8).truncate 32).zeroExtend 64), (88#64, 8, guard), (104#64, 8, r 3),
    (112#64, 8, r 12), (120#64, 8, r 13), (128#64, 8, r 14), (136#64, 8, r 15), (144#64, 8, r 5),
    (152#64, 8, back)]

/-- The registers and arguments are stored. -/
theorem executeSave (linked : Linked p m) (room : StackRoom p 67632 176 0 sp)
    (top : r 4 = sp + 152#64) (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 67632) (67632 + 176) (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 152#64) 8 = back)
    (first : readLE m (sp + 160#64) 8 = exec) (last : readLE m (sp + 168#64) 8 = err) :
    CheckedArrives p ⟨executeEntry, r, f, m, fs⟩ (fun t =>
      t.pc = executeEntry + 70 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 144#64 ∧
      t.regs 14 = r 2 ∧ t.regs 7 = r 7 ∧ t.regs 6 = r 6 ∧ t.regs 16 = 0 ∧ t.regs 17 = 0 ∧
      Changes (spots sp [(0#64, 152)]) m t.mem ∧
      Cells t.mem sp (savedCells r exec err guard back)) := by
  have ex := (linkedPiece linked .start).2
  replace linked := (linkedPiece linked .start).1
  simp only [Piece.image] at linked ex
  rw [show executeEntry = Piece.start.base + 0 by decide]
  x86_steps 12 linked ex room [top, StackReads.foreign away, canary, first, last] 70
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by dsimp only; spot_changes, ?_⟩
  simp only [Cells, savedCells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true, BitVec.add_zero]
  stack_reads [away]
  simp only [link, canary, and_self]

/-- The size of `n` headers as the code computes it. -/
private theorem headers (n : Nat) : (word n + word n <<< 1) <<< 3 = word (24 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

/-- The slots for the headers. -/
def openSlots : List (Word × Nat) := [(16#64, 8), (40#64, 8), (64#64, 24)]

/-- The outer block is requested. -/
theorem executeOuter (linked : Linked p m) (room : StackRoom p 67632 176 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 144#64) (from_ : r 7 = src) (count : r 6 = word n)
    (zero : r 16 = 0) (zero' : r 17 = 0) (few : n ≤ 8000512)
    (version : readLE m (sp + 36#64) 4 = v) (kind : v = 1 ∨ v = 3) :
    CheckedArrives p ⟨executeEntry + 70, r, f, m, fs⟩ (fun t =>
      if n = 0 then t.pc = executeEntry + (if v = 3 then 574 else 760) ∧ t.fsBase = fs ∧
        t.regs 4 = sp ∧ t.regs 5 = sp + 144#64 ∧ t.regs 14 = r 14 ∧
        Changes (spots sp openSlots) m t.mem ∧
        Cells t.mem sp [(64#64, 8, 0), (72#64, 8, 0), (80#64, 8, 0), (16#64, 8, 0), (40#64, 8, 0)]
      else ∃ (g : Nat → Word) (heap : Memory),
        Calling sp fs g heap (HeapService.new).base (executeEntry + 142) t ∧
        Changes (spots sp openSlots) m heap ∧ t.regs 7 = word (24 * n) ∧ g 3 = src ∧
        g 5 = sp + 144#64 ∧ g 12 = word (24 * n) ∧ g 14 = r 14 ∧ g 15 = src + word (24 * n)) := by
  have whole := linked
  have ex := (linkedPiece linked .start).2
  replace linked := (linkedPiece linked .start).1
  simp only [Piece.image] at linked ex
  rw [show executeEntry + 70 = Piece.start.base + 70 by decide]
  have big : (9223372036854775800#64 : Word).toNat = 9223372036854775800 := by decide
  have fits : decide (9223372036854775800 < 24 * n) = false := decide_eq_false (by omega)
  x86_steps 3 linked ex room [top, frame, from_, count, zero, zero', headers, big, fits,
    Counts.value (show 24 * n < 2 ^ 64 by omega), Bool.false_eq_true, ↓reduceIte]
  have test : (word (24 * n) == 0#64) = decide (n = 0) := by
    rw [show (0#64 : Word) = word 0 from rfl, Counts.same (by omega) (by decide)]
    simp
  by_cases none : n = 0
  · x86_steps 1 linked ex room [test, none, decide_true, ↓reduceIte]
    refine enterPiece .empty 0 (whole.slots (os := [(64#64, 24)]) room (by spot_changes)
      (by decide)) (by decide) fun code exE => ?_
    simp only [Piece.image] at code exE
    rcases kind with rfl | rfl
    · have other : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) ==
        BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)) = false := by decide
      x86_steps 6 code exE room [frame, version, other, Bool.not_false, ↓reduceIte]
      refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
        by dsimp only; unfold openSlots; spot_changes, ?_⟩
      simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      stack_reads
      exact ⟨trivial, trivial, trivial, trivial, trivial⟩
    · have same : (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64) ==
        BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)) = true := by decide
      x86_steps 6 code exE room [frame, version, same, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
        by dsimp only; unfold openSlots; spot_changes, ?_⟩
      simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      stack_reads
      exact ⟨trivial, trivial, trivial, trivial, trivial⟩
  · x86_steps 1 linked ex room [test, none, decide_false, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [top]
    exact ⟨by dsimp only; decide, _, .refl, _, _,
      ⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
        by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩,
      by unfold openSlots; spot_changes, rfl, from_, frame, rfl, rfl, rfl⟩

/-- The outer block is there. -/
theorem executeOpen (linked : Linked p m) (room : StackRoom p 67632 176 0 sp)
    (frame : r 5 = sp + 144#64) (from_ : r 3 = src) (size : r 12 = word (24 * n))
    (last : r 15 = src + word (24 * n)) (some : n ≠ 0) (few : n ≤ 8000512) :
    CheckedArrives p ⟨executeEntry + 142, r, f, m, fs⟩ (fun t =>
      t.pc = executeEntry + 278 ∧ t.fsBase = fs ∧ (∀ j, j ≠ 12 → t.regs j = r j) ∧
      Changes (spots sp [(16#64, 8), (40#64, 8), (64#64, 8), (80#64, 8)]) m t.mem ∧
      Cells t.mem sp [(16#64, 8, r 0), (40#64, 8, r 0), (64#64, 8, r 0),
        (80#64, 8, r 0 + word (24 * n))]) := by
  have ex := (linkedPiece linked .start).2
  replace linked := (linkedPiece linked .start).1
  simp only [Piece.image] at linked ex
  rw [show executeEntry + 142 = Piece.start.base + 142 by decide]
  have other : (src + word (24 * n) == src) = false := Counts.differ src (by omega) (by omega)
  x86_steps 6 linked ex room [frame, from_, size, last, other, Bool.false_eq_true,
    ↓reduceIte] 278
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun j n12 => by
    simp [put_apply, n12], by dsimp only; spot_changes, ?_⟩
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  stack_reads
  exact ⟨trivial, trivial, trivial, BitVec.add_comm _ _⟩

end BtcLean.Impl.ISA.X86.Witness
