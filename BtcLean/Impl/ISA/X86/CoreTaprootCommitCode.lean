import BtcLean.Impl.ISA.EvalImages
import BtcLean.Impl.ISA.CoreTaprootImages
import BtcLean.Impl.ISA.QuadEqual
import BtcLean.Impl.ISA.X86.CoreTaprootPieces
import BtcLean.Impl.ISA.X86.WitnessProgramDigestCode

/-!
  # The commitment check in x86-64 VerifyWitnessProgram

  Core inlines VerifyTaprootCommitment here. Five calls follow each other:
  the leaf hash, the constructors of the internal and the output key, the
  merkle root and the check of the tweak.

  Checked claims:
  * Each call has the arguments of the reference in its registers.
  * The leaf hash goes into the execution data.
  * The verdict leads to the test of the leaf version or to the error for a
    mismatch.
  * The leaf version 0xc0 leads to the tapscript, and every other version is
    valid.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open ShaReply (argument)
open StackBlock (spots)
open Witness (Linked programEntry)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp src control script data obj row err flags : Word}
  {r : Nat → Word} {f : Flags} {n len : Nat}

/-- A range outside the stack of the function. -/
abbrev Far (sp a : Word) (n : Nat) : Prop :=
  DisjointRead (sp - BitVec.ofNat 64 67808) (67808 + 744) a n

/-- The arguments of ComputeTapleafHash. -/
theorem leafCall (linked : Linked p m) (room : StackRoom p 67808 744 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 720#64) (rows : r 14 = src) (at_ : row = src + word (24 * n))
    (total : r 2 = word (24 * (n + 1))) (here : r 1 = control)
    (byte : UserSpan p.readable control 1) (read : UserSpan p.readable row 16)
    (away : Far sp row 16)
    (first : readLE m row 8 = script) (last : readLE m (row + 8#64) 8 = script + word len) :
    CheckedArrives p ⟨programEntry + 1613, r, f, m, fs⟩ (fun t => ∃ heap,
      Calling sp fs r heap coreAMD64ComputeTapleafHashBase (programEntry + 1666) t ∧
      t.regs 7 = sp + 64#64 ∧
      (t.regs 6).truncate 8 = (readLE m control 1).truncate 8 &&& 0xfe#8 ∧
      t.regs 2 = script ∧ t.regs 1 = word len ∧
      Changes (spots sp [(8#64, 16)]) m heap ∧ readLE heap (sp + 16#64) 8 = row) := by
  have ex := (linkedPiece linked .commit).2
  replace linked := (linkedPiece linked .commit).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1613 = Piece.commit.base + 16 by decide]
  have r0 : UserSpan p.readable row 8 := read.head 8 (by decide)
  have r8 : UserSpan p.readable (row + 8#64) 8 := read.at_ 8 8 (by decide)
  have place : src + (word (24 * (n + 1)) + 18446744073709551592#64) = row := by
    rw [at_, show 24 * (n + 1) = 24 * n + 24 by ring, ← Counts.add, BitVec.add_assoc,
      show (word 24 + 18446744073709551592#64 : Word) = 0#64 by decide, BitVec.add_zero]
  have a8 := away.field 8 8 (by decide)
  x86_steps 3 linked ex room [top, frame, StackReads.foreign a8, rows, total, here, place, first,
    last, Counts.distance]
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩,
    rfl, ?_, rfl, rfl, by spot_changes, ?_⟩
  · dsimp only [put_apply]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    generalize readLE m control 1 = b
    bv_decide
  · stack_reads

/-- The arguments of the constructor of the internal key. -/
theorem innerCall (linked : Linked p m) (room : StackRoom p 67808 744 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 720#64) (at_ : r 12 = row) (read : UserSpan p.readable row 16)
    (away : Far sp row 16)
    (first : readLE m row 8 = control) (last : readLE m (row + 8#64) 8 = control + word len)
    (long : 32 < len) (small : len < 2 ^ 32) (slot : readLE m (sp + 56#64) 8 = obj)
    (objRead : UserSpan p.readable obj 16) (objAway : Far sp obj 16)
    (start : readLE m obj 8 = data)
    (stop : readLE m (obj + 8#64) 8 = data + word 32) :
    CheckedArrives p ⟨programEntry + 1666, r, f, m, fs⟩ (fun t => ∃ heap,
      Calling sp fs r heap coreAMD64XOnlyPubKeyCtorBase (programEntry + 1773) t ∧
      t.regs 7 = sp + 208#64 ∧ t.regs 6 = control + 1#64 ∧ t.regs 2 = 32 ∧
      Changes (spots sp [(8#64, 8), (529#64, 32)]) m heap ∧
      readLE heap (sp + 8#64) 8 = sp + 208#64 ∧
      argument heap (sp + 529#64) 32 = argument m (sp + 64#64) 32) := by
  have ex := (linkedPiece linked .commit).2
  replace linked := (linkedPiece linked .commit).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1666 = Piece.commit.base + 69 by decide]
  have r0 : UserSpan p.readable row 8 := read.head 8 (by decide)
  have r8 : UserSpan p.readable (row + 8#64) 8 := read.at_ 8 8 (by decide)
  have o0 : UserSpan p.readable obj 8 := objRead.head 8 (by decide)
  have o8 : UserSpan p.readable (obj + 8#64) 8 := objRead.at_ 8 8 (by decide)
  have near : (decide ((word len).toNat < (32#64).toNat) || word len == 32#64) = false := by
    rw [Counts.value (by omega)]
    exact (Counts.upTo (k := 32) (by omega) (by decide)).trans (decide_eq_false (by omega))
  have full : (decide ((word 32).toNat < (31#64).toNat) || word 32 == 31#64) = false := by decide
  have a0 : Far sp row 8 := fun i lt => away i (by omega)
  have a8 := away.field 8 8 (by decide)
  have b0 : Far sp obj 8 := fun i lt => objAway i (by omega)
  have b8 := objAway.field 8 8 (by decide)
  x86_steps 6 linked ex room [top, frame, at_, slot, StackReads.foreign a0, StackReads.foreign a8,
    StackReads.foreign b0, StackReads.foreign b8, first, last, start, stop, Counts.distance,
    near, full, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩,
    rfl, rfl, rfl, by spot_changes, by stack_reads, argument_quad.mpr fun i lt => ?_⟩
  interval_cases i <;>
    simp only [word, Nat.reduceMul, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] <;>
    stack_reads

/-- The arguments of the constructor of the output key. -/
theorem outerCall (linked : Linked p m) (room : StackRoom p 67808 744 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 720#64) (slot : readLE m (sp + 56#64) 8 = obj)
    (objRead : UserSpan p.readable obj 16) (start : readLE m obj 8 = data)
    (stop : readLE m (obj + 8#64) 8 = data + word 32) :
    CheckedArrives p ⟨programEntry + 1773, r, f, m, fs⟩ (fun t => ∃ heap,
      Calling sp fs r heap coreAMD64XOnlyPubKeyCtorBase (programEntry + 1812) t ∧
      t.regs 7 = sp + 240#64 ∧ t.regs 6 = data ∧ t.regs 2 = 32 ∧
      Changes (spots sp [(56#64, 8)]) m heap ∧ readLE heap (sp + 56#64) 8 = sp + 240#64) := by
  have ex := (linkedPiece linked .commit).2
  replace linked := (linkedPiece linked .commit).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1773 = Piece.commit.base + 176 by decide]
  have o0 : UserSpan p.readable obj 8 := objRead.head 8 (by decide)
  have o8 : UserSpan p.readable (obj + 8#64) 8 := objRead.at_ 8 8 (by decide)
  x86_steps 2 linked ex room [top, frame, slot, start, stop, Counts.distance]
  exact ⟨by dsimp only; decide, _, .refl, _, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩,
    rfl, rfl, rfl, by spot_changes, by stack_reads⟩

/-- The arguments of ComputeTaprootMerkleRoot. -/
theorem rootCall (linked : Linked p m) (room : StackRoom p 67808 744 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 720#64) (at_ : r 12 = row) (read : UserSpan p.readable row 16)
    (first : readLE m row 8 = control) (last : readLE m (row + 8#64) 8 = control + word len) :
    CheckedArrives p ⟨programEntry + 1812, r, f, m, fs⟩ (fun t => ∃ heap,
      Calling sp fs r heap coreAMD64ComputeTaprootMerkleRootBase (programEntry + 1856) t ∧
      t.regs 7 = sp + 272#64 ∧ t.regs 6 = control ∧ t.regs 2 = word len ∧
      t.regs 1 = sp + 529#64 ∧
      Changes (spots sp [(0#64, 8)]) m heap ∧ readLE heap sp 8 = sp + 272#64) := by
  have ex := (linkedPiece linked .commit).2
  replace linked := (linkedPiece linked .commit).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1812 = Piece.commit.base + 215 by decide]
  have r0 : UserSpan p.readable row 8 := read.head 8 (by decide)
  have r8 : UserSpan p.readable (row + 8#64) 8 := read.at_ 8 8 (by decide)
  x86_steps 2 linked ex room [top, frame, at_, first, last, Counts.distance]
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩,
    rfl, rfl, rfl, rfl, ?_, by stack_reads⟩
  exact StackReads.spotTop .refl (by simp)

/-- The arguments of CheckTapTweak. -/
theorem tweakCall (linked : Linked p m) (room : StackRoom p 67808 744 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 720#64) (at_ : r 12 = row) (read : UserSpan p.readable row 16)
    (first : readLE m row 8 = control) (byte : UserSpan p.readable control 1)
    (root : readLE m sp 8 = sp + 272#64) (inner : readLE m (sp + 8#64) 8 = sp + 208#64)
    (outer : readLE m (sp + 56#64) 8 = sp + 240#64) :
    CheckedArrives p ⟨programEntry + 1856, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m coreAMD64XOnlyCheckTapTweakBase (programEntry + 1892) t ∧
      t.regs 7 = sp + 240#64 ∧ t.regs 6 = sp + 208#64 ∧ t.regs 2 = sp + 272#64 ∧
      (t.regs 1).truncate 8 = (readLE m control 1).truncate 8 &&& 1#8) := by
  have ex := (linkedPiece linked .commit).2
  replace linked := (linkedPiece linked .commit).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1856 = Piece.commit.base + 259 by decide]
  have r0 : UserSpan p.readable row 8 := read.head 8 (by decide)
  x86_steps 1 linked ex room [top, frame, at_, first, root, inner, outer]
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩,
    rfl, rfl, rfl, ?_⟩
  dsimp only [put_apply]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  generalize readLE m control 1 = b
  bv_decide

/-- The commitment is wrong. -/
theorem tweakBad (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (status : r 13 = err) (some : err ≠ 0)
    (write : UserSpan p.writable err 4) (empty : readLE m (sp + 140#64) 4 = 0)
    (value : (r 0).truncate 8 = 0#8) :
    CheckedArrives p ⟨programEntry + 1892, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 300 ∧ t.fsBase = fs ∧ t.regs 0 = 0 ∧ (∀ j, j ≠ 0 → t.regs j = r j) ∧
      t.mem = storeLE 4 (storeLE 1 m (sp + 56#64) (r 0)) err 39) := by
  have whole := linked
  have ex := (linkedPiece linked .commit).2
  replace linked := (linkedPiece linked .commit).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1892 = Piece.commit.base + 295 by decide]
  have none : (err == 0#64) = false := beq_false_of_ne some
  have no : (!BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 0#8)) == 0#64) =
      false := by decide
  x86_steps 3 linked ex room [frame, value, no, empty, status, none, Bool.false_eq_true,
    ↓reduceIte]
  rw [ite_eq_left (by decide)]
  refine Witness.Program.enterPiece .mismatch 22 (whole.slots (os := [(56#64, 1)]) room
    (by spot_changes) (by decide)) (by decide) fun linked ex => ?_
  simp only [Witness.Program.Piece.image] at linked ex
  x86_steps 2 linked ex room [status]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl,
    fun j zero => by simp [put_apply, zero], rfl⟩

/-- The commitment is right. -/
theorem tweakGood (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (value : (r 0).truncate 8 = 1#8) :
    CheckedArrives p ⟨programEntry + 1892, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 2105 ∧ t.fsBase = fs ∧ t.regs = r ∧
      t.mem = storeLE 1 m (sp + 56#64) (r 0)) := by
  have ex := (linkedPiece linked .commit).2
  replace linked := (linkedPiece linked .commit).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1892 = Piece.commit.base + 295 by decide]
  have yes : (!BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 1#8)) == 0#64) =
      true := by decide
  x86_steps 2 linked ex room [frame, value, yes, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

/-- The leaf version chooses the tapscript rules. -/
theorem leafTapscript (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (at_ : r 12 = row) (read : UserSpan p.readable row 8)
    (first : readLE m row 8 = control) (byte : UserSpan p.readable control 1)
    (away : Far sp control 1)
    (version : (readLE m control 1).truncate 8 &&& 0xfe#8 = 0xc0#8) :
    CheckedArrives p ⟨programEntry + 2105, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 2282 ∧ t.fsBase = fs ∧ (∀ j, j ≠ 0 → t.regs j = r j) ∧
      t.mem = storeLE 1 m (sp + 528#64) 1) := by
  have ex := (linkedPiece linked .leaf).2
  replace linked := (linkedPiece linked .leaf).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 2105 = Piece.leaf.base + 0 by decide]
  have mark (v : Word) : (BitVec.zeroExtend 64 (BitVec.truncate 32
      (v &&& 18446744073709551614#64)) <<< 56 == BitVec.zeroExtend 64 192#8 <<< 56) =
      decide (v.truncate 8 &&& 0xfe#8 = 0xc0#8) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    bv_decide
  x86_steps 2 linked ex room [frame, at_, first, StackReads.foreign away, mark, version,
    decide_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    fun j zero => by simp [put_apply, zero], rfl⟩

/-- A leaf with another version is valid. -/
theorem leafUnknown (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (at_ : r 12 = row) (read : UserSpan p.readable row 8)
    (first : readLE m row 8 = control) (byte : UserSpan p.readable control 1)
    (away : Far sp control 1)
    (version : (readLE m control 1).truncate 8 &&& 0xfe#8 ≠ 0xc0#8)
    (word_ : readLE m (sp + 52#64) 4 = flags) (plain : flags &&& 262144#64 = 0)
    (status : r 13 = err) (some : err ≠ 0) (write : UserSpan p.writable err 4)
    (empty : readLE m (sp + 140#64) 4 = 0) :
    CheckedArrives p ⟨programEntry + 2105, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 300 ∧ t.fsBase = fs ∧ t.regs 0 = 0 ∧ (∀ j, j ≠ 0 → t.regs j = r j) ∧
      t.mem = storeLE 4 (storeLE 1 m (sp + 528#64) 1) err 0) := by
  have whole := linked
  have ex := (linkedPiece linked .leaf).2
  replace linked := (linkedPiece linked .leaf).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 2105 = Piece.leaf.base + 0 by decide]
  have none : (err == 0#64) = false := beq_false_of_ne some
  have mark (v : Word) : (BitVec.zeroExtend 64 (BitVec.truncate 32
      (v &&& 18446744073709551614#64)) <<< 56 == BitVec.zeroExtend 64 192#8 <<< 56) =
      decide (v.truncate 8 &&& 0xfe#8 = 0xc0#8) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    bv_decide
  x86_steps 3 linked ex room [frame, at_, first, StackReads.foreign away, mark, version, empty,
    word_, plain, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_left (by decide)]
  refine enterPiece .accept 0 (whole.slots (os := [(528#64, 1)]) room (by spot_changes)
    (by decide)) (by decide) fun linked ex => ?_
  simp only [Piece.image] at linked ex
  x86_steps 3 linked ex room [status, none, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl,
    fun j zero => by simp [put_apply, zero], rfl⟩

end BtcLean.Impl.ISA.X86.CoreTaproot
