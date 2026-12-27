import BtcLean.Impl.ISA.X86.CoreTaprootPieces
import BtcLean.Impl.ISA.X86.WitnessProgramEnter

/-!
  # The Taproot tests of x86-64 VerifyWitnessProgram

  The prologue is the one of version 0. Version 1 needs a program of 32
  bytes, no wrapping in P2SH and the TAPROOT flag.

  Checked claims:
  * The prologue also marks every field of the execution data as unset.
  * A 32-byte program of version 1 leads to the Taproot rules exactly when
    the flag is set.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)
open Witness (Linked programEntry programCells)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp guard err back src nested obj ptr flags : Word}
  {r : Nat → Word} {f : Flags} {n : Nat}

/-- The flags in the execution data. The first four mark the leaf hash, the
position of the last code separator, the annex and the weight. The last
one marks the hash of the signed output. -/
def execCells : List (Word × Nat × Word) :=
  [(528#64, 1, 0), (561#64, 1, 0), (568#64, 1, 0), (602#64, 1, 0), (648#64, 1, 0)]

/-- The registers and arguments are stored, and the execution data is
empty. -/
theorem save (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (top : r 4 = sp + 728#64) (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 67808) (67808 + 744) (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 728#64) 8 = back)
    (arg : readLE m (sp + 736#64) 4 = nested) (items : UserSpan p.readable (r 7) 16)
    (itemsAway : DisjointRead (sp - BitVec.ofNat 64 67808) (67808 + 744) (r 7) 16)
    (first : readLE m (r 7) 8 = src) (last : readLE m (r 7 + 8#64) 8 = src + word (24 * n))
    (few : n ≤ 4000000) :
    CheckedArrives p ⟨programEntry, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 183 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 720#64 ∧
      t.regs 0 = word (24 * n) ∧ t.regs 3 = r 7 ∧
      t.regs 7 = ((r 6).truncate 32).zeroExtend 64 ∧ t.regs 9 = r 9 ∧ t.regs 12 = word n ∧
      t.regs 13 = r 9 ∧ t.regs 14 = src ∧ t.regs 15 = (nested.truncate 32).zeroExtend 64 ∧
      Changes (spots sp [(0#64, 736)]) m t.mem ∧
      Cells t.mem sp (execCells ++ programCells r guard back n)) := by
  have ex := (Witness.Program.linkedPiece linked .start).2
  replace linked := (Witness.Program.linkedPiece linked .start).1
  simp only [Witness.Program.Piece.image] at linked ex
  rw [show programEntry = Witness.Program.Piece.start.base + 0 by decide]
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
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, by dsimp only; spot_changes, ?_⟩
  simp only [Cells, programCells, execCells, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  stack_reads [away]
  simp only [link, true_and, and_true]
  exact ⟨by decide, by decide, by decide, by decide, by decide, StackReads.cleared _ sp 136#64⟩

/-- Version 1 with 32 bytes outside P2SH leads to the Taproot rules when the
flag is set and to the exit with success otherwise. -/
theorem kind (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (version : r 7 = 1) (bare : (r 15).truncate 8 = 0#8)
    (slot : readLE m (sp + 56#64) 8 = obj) (read : UserSpan p.readable obj 16)
    (first : readLE m obj 8 = ptr) (last : readLE m (obj + 8#64) 8 = ptr + word 32)
    (word_ : readLE m (sp + 52#64) 4 = flags) (small : (flags.truncate 32).zeroExtend 64 = flags) :
    CheckedArrives p ⟨programEntry + 183, r, f, m, fs⟩ (fun t =>
      t.pc = (if flags &&& 131072#64 = 0#64 then programEntry + 449 else programEntry + 1328) ∧
      t.fsBase = fs ∧ (∀ j, j ≠ 1 → j ≠ 2 → t.regs j = r j) ∧
      t.mem = m) := by
  have whole := linked
  have ex := (Witness.Program.linkedPiece linked .start).2
  replace linked := (Witness.Program.linkedPiece linked .start).1
  simp only [Witness.Program.Piece.image] at linked ex
  rw [show programEntry + 183 = Witness.Program.Piece.start.base + 183 by decide]
  have o0 : UserSpan p.readable obj 8 := read.head 8 (by decide)
  have o8 : UserSpan p.readable (obj + 8#64) 8 := read.at_ 8 8 (by decide)
  x86_steps 1 linked ex room [version]
  refine enterPiece .route 0 whole (by decide) fun linked ex => ?_
  simp only [Piece.image] at linked ex
  x86_steps 1 linked ex room [version, beq_self_eq_true, ↓reduceIte]
  refine enterPiece .entry 0 whole (by decide) fun linked ex => ?_
  simp only [Piece.image] at linked ex
  have size : (word 32 == 32#64) = true := by decide
  x86_steps 1 linked ex room [frame, slot, first, last, Counts.distance, size, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  have none : (!BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 0#8)) ==
      0#64) = false := by decide
  x86_steps 1 linked ex room [bare, none, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex room [frame, word_]
  have same : ((flags &&& 131072#64).truncate 32).zeroExtend 64 = flags &&& 131072#64 := by
    bv_decide
  rw [same]
  by_cases off : flags &&& 131072#64 = 0#64
  · rw [show (!(flags &&& 131072#64 == 0#64)) = false by rw [off]; rfl, ite_eq_left off]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
      fun j one two => by simp [put_apply, one, two], rfl⟩
  · rw [show (!(flags &&& 131072#64 == 0#64)) = true by rw [beq_false_of_ne off]; rfl,
      ite_eq_right off]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
      fun j one two => by simp [put_apply, one, two], rfl⟩

end BtcLean.Impl.ISA.X86.CoreTaproot
