import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.InterpreterRows

/-!
  # The prologue of EvalScript on x86-64

  The function saves six registers, stores its arguments and the stack guard,
  and tests the guard bytes of its four static vectors.

  Checked claims:
  * Every saved word and every argument is in its slot.
  * Nothing outside the frame changes.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp guard err back : Word} {r : Nat → Word} {f : Flags}

/-- The local variables and the saved registers. -/
def bodySlots : List (Word × Nat) := [(0#64, 1848)]

/-- The slots after the first stores. -/
def openedCells (r : Nat → Word) (err guard back : Word) : List (Word × Nat × Word) :=
  [(160#64, 8, r 7), (104#64, 4, ((r 2).truncate 32).zeroExtend 64), (72#64, 8, r 1),
    (172#64, 4, ((r 8).truncate 32).zeroExtend 64), (80#64, 8, r 9), (152#64, 8, err),
    (1784#64, 8, guard), (1800#64, 8, r 3), (1808#64, 8, r 12), (1816#64, 8, r 13),
    (1824#64, 8, r 14), (1832#64, 8, r 15), (1840#64, 8, r 5), (1848#64, 8, back)]

/-- The registers and arguments are stored. -/
theorem enterSave (linked : Linked p m) (room : StackRoom p 65760 1856 8 sp)
    (top : r 4 = sp + 1848#64) (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 65760) (65760 + 1856) (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (errArg : readLE m (sp + 1856#64) 8 = err)
    (link : readLE m (sp + 1848#64) 8 = back) :
    CheckedArrives p ⟨evalEntry, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 87 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 6 ∧ Changes (spots sp bodySlots) m t.mem ∧
      Cells t.mem sp (openedCells r err guard back)) := by
  have ex := (linked.piece .start).2
  replace linked := (linked.piece .start).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry = Piece.start.base + 0 by decide]
  x86_steps 13 linked ex room [top, errArg, StackReads.foreign away, canary]
  x86_steps 1 linked ex room [top] 87
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, rfl, rfl, rfl,
    by dsimp only; spot_changes, ?_⟩
  simp only [Cells, openedCells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  stack_reads
  simp only [link, and_self]

/-- The guard bytes of the static vectors, as offsets from the function. -/
def staticGuards : List Word := [8022232#64, 8022216#64, 8022184#64, 8022152#64]

/-- Every static vector has been initialised. -/
theorem enterStatics (linked : Linked p m)
    (ready : ∀ g ∈ staticGuards, readLE m (evalEntry + g) 1 = 1 ∧
      UserSpan p.readable (evalEntry + g) 1) :
    CheckedArrives p ⟨evalEntry + 87, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 166 ∧ t.fsBase = fs ∧ t.mem = m ∧ ∀ j, j ≠ 0 → t.regs j = r j) := by
  have ex := (linked.piece .start).2
  replace linked := (linked.piece .start).1
  simp only [Piece.image] at linked ex
  simp only [staticGuards, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] at ready
  obtain ⟨⟨g1, s1⟩, ⟨g2, s2⟩, ⟨g3, s3⟩, ⟨g4, s4⟩⟩ := ready
  rw [show evalEntry + 87 = Piece.start.base + 87 by decide]
  have start : evalEntry = Piece.start.base := by decide
  rw [start] at g1 g2 g3 g4 s1 s2 s3 s4
  have set_ : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 8 1#64))) == 0#64) = false := by decide
  x86_steps 1 linked ex linked [g1, set_, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex linked [g2, set_, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex linked [g3, set_, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
  x86_steps 1 linked ex linked [g4, set_, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, fun j ne => by
    simp [put_apply, ne]⟩

end BtcLean.Impl.ISA.X86.Interpreter
