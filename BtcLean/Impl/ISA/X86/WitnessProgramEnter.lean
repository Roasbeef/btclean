import BtcLean.Impl.ISA.X86.CheckSigPushEnter
import BtcLean.Impl.ISA.X86.FrameState
import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.WitnessProgramPieces
import BtcLean.Impl.ISA.X86.WitnessScriptEnter

/-!
  # The prologue of x86-64 VerifyWitnessProgram

  The function saves its arguments, clears its script object and counts the
  witness items. For version 0 the size of the program selects the kind of
  spend.

  Checked claims:
  * Every argument is in its slot and the script object is empty.
  * A program of 20 bytes is a key hash and one of 32 bytes a script hash.
    Any other size is an error.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open Program
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp guard err back src nested obj ptr : Word}
  {r : Nat → Word} {f : Flags} {n : Nat}

/-- The slots after the prologue. -/
def programCells (r : Nat → Word) (guard back : Word) (n : Nat) : List (Word × Nat × Word) :=
  [(32#64, 8, word n), (40#64, 8, r 8), (52#64, 4, ((r 1).truncate 32).zeroExtend 64),
    (56#64, 8, r 2), (140#64, 4, 0), (664#64, 8, guard), (680#64, 8, r 3), (688#64, 8, r 12),
    (696#64, 8, r 13), (704#64, 8, r 14), (712#64, 8, r 15), (720#64, 8, r 5), (728#64, 8, back)]

/-- The registers and arguments are stored. -/
theorem programSave (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (top : r 4 = sp + 728#64) (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 67808) (67808 + 744) (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 728#64) 8 = back)
    (arg : readLE m (sp + 736#64) 4 = nested) (items : UserSpan p.readable (r 7) 16)
    (itemsAway : DisjointRead (sp - BitVec.ofNat 64 67808) (67808 + 744) (r 7) 16)
    (first : readLE m (r 7) 8 = src) (last : readLE m (r 7 + 8#64) 8 = src + word (24 * n))
    (few : n ≤ 4000000) :
    CheckedArrives p ⟨programEntry, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 183 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 720#64 ∧
      t.regs 0 = word (24 * n) ∧ t.regs 6 = r 2 ∧
      t.regs 7 = ((r 6).truncate 32).zeroExtend 64 ∧ t.regs 9 = r 9 ∧ t.regs 12 = word n ∧
      t.regs 13 = r 9 ∧ t.regs 14 = src ∧ t.regs 15 = (nested.truncate 32).zeroExtend 64 ∧
      t.regs 16 = 0 ∧ t.regs 17 = 0 ∧
      Changes (spots sp [(0#64, 736)]) m t.mem ∧
      Cells t.mem sp (programCells r guard back n)) := by
  have ex := (linkedPiece linked .start).2
  replace linked := (linkedPiece linked .start).1
  simp only [Piece.image] at linked ex
  rw [show programEntry = Piece.start.base + 0 by decide]
  have i0 : UserSpan p.readable (r 7) 8 := items.head 8 (by decide)
  have i8 : UserSpan p.readable (r 7 + 8#64) 8 := items.at_ 8 8 (by decide)
  have a0 : DisjointRead (sp - BitVec.ofNat 64 67808) (67808 + 744) (r 7) 8 := fun i lt =>
    itemsAway i (by omega)
  have a8 := itemsAway.field 8 8 (by decide)
  have count : (word (24 * n)).sshiftRight 3 * 12297829382473034411#64 = word n := by
    have := RV64.Eval.count 0 (n := n) (by omega)
    simpa using this
  x86_steps 22 linked ex room [top, StackReads.foreign away, canary, arg, StackReads.foreign a0,
    StackReads.foreign a8, first, last, Counts.distance, count] 183
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, by dsimp only; spot_changes, ?_⟩
  simp only [Cells, programCells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  stack_reads [away]
  simp only [link, true_and, and_true]
  exact StackReads.cleared _ sp 136#64

/-- The size of the program selects the kind of spend. -/
theorem programKind (linked : Linked p m)
    (version : r 7 = 0) (object : r 6 = obj) (read : UserSpan p.readable obj 16)
    (first : readLE m obj 8 = ptr) (last : readLE m (obj + 8#64) 8 = ptr + word n)
    (small : n < 2 ^ 32) :
    CheckedArrives p ⟨programEntry + 183, r, f, m, fs⟩ (fun t =>
      t.pc = (if n = 32 then programEntry + 368 else if n = 20 then programEntry + 544
        else programEntry + 214) ∧ t.fsBase = fs ∧ (∀ j, j ≠ 2 → t.regs j = r j) ∧
      t.mem = m) := by
  have ex := (linkedPiece linked .start).2
  replace linked := (linkedPiece linked .start).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 183 = Piece.start.base + 183 by decide]
  have o0 : UserSpan p.readable obj 8 := read.head 8 (by decide)
  have o8 : UserSpan p.readable (obj + 8#64) 8 := read.at_ 8 8 (by decide)
  x86_steps 1 linked ex linked [version, zeroLow, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  have t32 : (word n == 32#64) = decide (n = 32) := Counts.same (by omega) (by decide)
  have t20 : (word n == 20#64) = decide (n = 20) := Counts.same (by omega) (by decide)
  x86_steps 1 linked ex linked [object, first, last, Counts.distance, t32]
  by_cases h32 : n = 32
  · simp only [h32, decide_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun j n2 => by
      simp [put_apply, n2], rfl⟩
  simp only [h32, decide_false, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex linked [t20]
  by_cases h20 : n = 20
  · simp only [h20, decide_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun j n2 => by
      simp [put_apply, n2], rfl⟩
  simp only [h20, decide_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun j n2 => by
      simp [put_apply, n2], rfl⟩

end BtcLean.Impl.ISA.X86.Witness
