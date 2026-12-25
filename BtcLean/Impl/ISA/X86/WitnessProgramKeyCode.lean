import BtcLean.Impl.ISA.X86.WitnessInsertCode
import BtcLean.Impl.ISA.X86.WitnessProgramPieces
import BtcLean.Impl.ISA.X86.WitnessScriptPieces

/-!
  # The script for a key hash on x86-64

  For a program of 20 bytes VerifyWitnessProgram builds the script of a
  payment to a key hash in a local object. These are the blocks between its
  calls.

  Checked claims:
  * The opcodes 0x76, 0xa9, 0x88 and 0xac are inserted at the end of the
    script, and the program is pushed between the second and the third.
  * ExecuteWitnessScript then runs the script on the two witness items.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open Program
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp checker flags program : Word}
  {r : Nat → Word} {f : Flags} {n : Nat}

/-- The insertion of the byte `op` that waits at `q` is about to start. -/
structure InsertCall (r : Nat → Word) (m : Memory) (fs sp q back : Word) (op : BitVec 8) (n : Nat)
    (t : State) (heap : Memory) : Prop where
  /-- The call. -/
  call : Calling sp fs t.regs heap insertEntry back t
  /-- RDI: the object. -/
  dst : t.regs 7 = sp + 112#64
  /-- RSI: the end of the script. -/
  place : t.regs 6 = sp + 112#64 + word n
  /-- RDX: the address of the byte. -/
  src : t.regs 2 = sp + q
  /-- The byte. -/
  byte : heap (sp + q) = op
  /-- Nothing else has changed. -/
  keep : Changes (spots sp [(q, 1)]) m heap
  /-- The live registers. -/
  regs : ∀ j ∈ [5, 13, 14], t.regs j = r j

/-- Facts about the size of an inline script. -/
private theorem sizeFacts (short : n < 28) :
    (word n).toNat = n ∧ (word n == 28#64) = false ∧ decide (n < (28#64 : Word).toNat) = true := by
  refine ⟨Counts.value (by omega), ?_, decide_eq_true short⟩
  have := Counts.same (n := n) (k := 28) (by omega) (by decide)
  rw [show word 28 = 28#64 from rfl] at this
  rw [this]; simp; omega

/-- The first opcode, for the empty script. -/
theorem keyDup (linked : Linked p m) (room : StackRoom p 67808 744 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 720#64) :
    CheckedArrives p ⟨programEntry + 1080, r, f, m, fs⟩ (fun t => ∃ heap,
      InsertCall r m fs sp 108 (programEntry + 1112) 0x76 0 t heap ∧ t.regs 3 = sp + 112#64) := by
  have ex := (linkedPiece linked .key).2
  replace linked := (linkedPiece linked .key).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1080 = Piece.key.base + 0 by decide]
  x86_steps 2 linked ex room [top, frame]
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, rfl, ?_, rfl, ?_,
    by spot_changes, by simp [put_apply]⟩, rfl⟩
  · exact (BitVec.add_zero _).symm
  · simp [storeLE]

/-- The second opcode. -/
theorem keyHash (linked : Linked p m) (room : StackRoom p 67808 744 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 720#64) (object : r 3 = sp + 112#64)
    (size : readLE m (sp + 140#64) 4 = word n) (short : n < 28) :
    CheckedArrives p ⟨programEntry + 1112, r, f, m, fs⟩ (fun t => ∃ heap,
      InsertCall r m fs sp 109 (programEntry + 1162) 0xa9 n t heap ∧ t.regs 3 = sp + 112#64) := by
  have ex := (linkedPiece linked .key).2
  replace linked := (linkedPiece linked .key).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1112 = Piece.key.base + 32 by decide]
  obtain ⟨value, some, less⟩ := sizeFacts short
  x86_steps 3 linked ex room [top, frame, object, size, Counts.low (n := n) (by omega), value,
    some, less, Counts.low28, Bool.or_false, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, rfl,
    (BitVec.add_assoc ..).symm, rfl, ?_, by spot_changes, by simp [put_apply]⟩, object⟩
  simp [storeLE]

/-- The program is pushed. -/
theorem keyPush (linked : Linked p m) (room : StackRoom p 67808 744 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 720#64) (object : r 3 = sp + 112#64)
    (arg : readLE m (sp + 56#64) 8 = program) :
    CheckedArrives p ⟨programEntry + 1162, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m push (programEntry + 1177) t ∧ t.regs 7 = sp + 112#64 ∧
      t.regs 6 = program) := by
  have ex := (linkedPiece linked .key).2
  replace linked := (linkedPiece linked .key).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1162 = Piece.key.base + 82 by decide]
  x86_steps 1 linked ex room [top, frame, object, arg]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl,
    rfl⟩

/-- The third opcode. -/
theorem keyVerify (linked : Linked p m) (room : StackRoom p 67808 744 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 720#64) (object : r 0 = sp + 112#64)
    (size : readLE m (sp + 140#64) 4 = word n) (short : n < 28) :
    CheckedArrives p ⟨programEntry + 1177, r, f, m, fs⟩ (fun t => ∃ heap,
      InsertCall r m fs sp 110 (programEntry + 1226) 0x88 n t heap ∧ t.regs 3 = r 3 ∧
      t.regs 15 = sp + 112#64) := by
  have ex := (linkedPiece linked .key).2
  replace linked := (linkedPiece linked .key).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1177 = Piece.key.base + 97 by decide]
  obtain ⟨value, some, less⟩ := sizeFacts short
  x86_steps 3 linked ex room [top, frame, object, size, Counts.low (n := n) (by omega), value,
    some, less, Counts.low28, Bool.or_false, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, rfl,
    (BitVec.add_assoc ..).symm, rfl, ?_, by spot_changes, by simp [put_apply]⟩, rfl, rfl⟩
  simp [storeLE]

/-- The fourth opcode. -/
theorem keyCheck (linked : Linked p m) (room : StackRoom p 67808 744 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 720#64) (object : r 15 = sp + 112#64)
    (size : readLE m (sp + 140#64) 4 = word n) (short : n < 28) :
    CheckedArrives p ⟨programEntry + 1226, r, f, m, fs⟩ (fun t => ∃ heap,
      InsertCall r m fs sp 111 (programEntry + 1270) 0xac n t heap ∧ t.regs 3 = r 3) := by
  have ex := (linkedPiece linked .key).2
  replace linked := (linkedPiece linked .key).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1226 = Piece.key.base + 146 by decide]
  obtain ⟨value, some, less⟩ := sizeFacts short
  x86_steps 3 linked ex room [top, frame, object, size, Counts.low (n := n) (by omega), value,
    some, less, Counts.low28, Bool.or_false, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, rfl,
    (BitVec.add_assoc ..).symm, rfl, ?_, by spot_changes, by simp [put_apply]⟩, rfl⟩
  simp [storeLE]

/-- ExecuteWitnessScript is called with both witness items. -/
theorem keyCall (linked : Linked p m) (room : StackRoom p 67808 744 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 720#64) (object : r 3 = sp + 112#64)
    (user : readLE m (sp + 40#64) 8 = checker) (word_ : readLE m (sp + 52#64) 4 = flags) :
    CheckedArrives p ⟨programEntry + 1270, r, f, m, fs⟩ (fun t =>
      t.pc = executeEntry ∧ t.fsBase = fs ∧ t.regs 4 = sp + 18446744073709551592#64 ∧
      (∀ j ∈ calleeSaved, t.regs j = r j) ∧ t.regs 7 = r 14 ∧ t.regs 6 = 2 ∧
      t.regs 2 = sp + 112#64 ∧ t.regs 1 = (flags.truncate 32).zeroExtend 64 ∧ t.regs 8 = 1 ∧
      t.regs 9 = checker ∧ Changes (spots sp [(18446744073709551592#64, 24)]) m t.mem ∧
      Cells t.mem sp [(18446744073709551592#64, 8, programEntry + 1315),
        (18446744073709551600#64, 8, sp + 528#64), (18446744073709551608#64, 8, r 13)]) := by
  have ex := (linkedPiece linked .key).2
  replace linked := (linkedPiece linked .key).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1270 = Piece.key.base + 190 by decide]
  x86_steps 3 linked ex room [top, frame, object, user, word_]
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
    rfl, rfl, by spot_changes, ?_⟩
  · simp [calleeSaved, put_apply]
  · simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    stack_reads
    exact ⟨by decide, trivial, trivial⟩

/-- The code for both kinds of spends goes on in one place. -/
theorem keyBack (linked : Linked p m) :
    CheckedArrives p ⟨programEntry + 1315, r, f, m, fs⟩ (fun t =>
      t = ⟨programEntry + 1003, r, f, m, fs⟩) := by
  have ex := (linkedPiece linked .key).2
  replace linked := (linkedPiece linked .key).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1315 = Piece.key.base + 235 by decide]
  x86_block linked
  refine ⟨by dsimp only; decide, _, .refl, ?_⟩
  dsimp only
  rw [show Piece.key.base + (235#64 + (5#64 + BitVec.ofInt 64 (-317))) = programEntry + 1003 by
    decide]

end BtcLean.Impl.ISA.X86.Witness
