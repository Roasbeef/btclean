import BtcLean.Impl.ISA.RV64.CoreCounts
import BtcLean.Impl.ISA.RV64.CoreProgramCallCode
import BtcLean.Impl.ISA.RV64.CorePushEnter
import BtcLean.Impl.ISA.RV64.CoreWitnessInsertCode

/-!
  # RV64 VerifyWitnessProgram builds the script of a key hash

  Four opcodes are inserted one by one, and the program is pushed between
  the second and the third.

  Checked claims:
  * Every opcode waits in a slot of its own, and the insertion gets the end
    of the script as its place.
  * The push gets the program.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (keepRegs headRegs)
open CoreSpend hiding Linked
open Program
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {C : ProgramCall} {r : Nat → Word} {src : Word} {n l : Nat}

/-- The registers after the push. S1 is the script that the push returned. -/
def ProgramCall.pushed (C : ProgramCall) (src : Word) : List (Nat × Word) :=
  C.making src ++ [(9, C.sp + 152#64)]

/-- The register of the returned script. -/
private theorem pushedRegs (h : Regs (C.pushed src) r) : r 9 = C.sp + 152#64 :=
  h (9, _) (by simp [ProgramCall.pushed])

/-- Every callee keeps the registers after the push. -/
theorem pushedOwn : ∀ v ∈ C.pushed src, v.1 ∈ CoreSha.saved ∨ v = (2, C.sp) := by
  intro v mem
  rcases List.mem_append.mp mem with mem | mem
  · exact makingOwn v mem
  · obtain rfl := List.mem_singleton.mp mem
    simp [CoreSha.saved]

/-- The byte `op` waits at the offset `q`. The insertion is about to append
it to the local script of `n` bytes. -/
structure InsertCall (C : ProgramCall) (vals : List (Nat × Word)) (m : Memory) (q back : Word)
    (op : BitVec 8) (n : Nat) (t : State) : Prop where
  /-- The program counter. -/
  pc : t.pc = insertEntry
  /-- The return address. -/
  link : t.regs 1 = back
  /-- The script. -/
  dst : t.regs 10 = C.sp + 152#64
  /-- Its end. -/
  place : t.regs 11 = C.sp + 152#64 + word n
  /-- The byte. -/
  from_ : t.regs 12 = C.sp + q
  /-- The registers of the caller. -/
  regs : Regs vals t.regs
  /-- Only the slot of the byte has changed. -/
  keep : Changes (spots C.sp [(q, 1)]) m t.mem
  /-- The byte. -/
  byte : t.mem (C.sp + q) = op

/-- A stored byte is read back. -/
private theorem stored_byte (a v : Word) : storeLE 1 m a v a = v.truncate 8 := by
  simp [storeLE]

/-- Show that a step keeps the registers of the script. -/
local macro "key_kept" : tactic => `(tactic| simp [ProgramCall.pushed, ProgramCall.making,
  ProgramCall.ground, ProgramCall.live, put_apply])

/-- The first opcode is OP_DUP. -/
theorem keyDup (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.main src n) r) :
    CheckedArrives p ⟨programEntry + 678, r, m⟩ fun t =>
      InsertCall C (C.making src) m 52#64 (programEntry + 700) 0x76 0 t := by
  obtain ⟨r2, r3, r4, r21, r8, r18, r22, r26⟩ := groundRegs (headRegs hold)
  refine enterPiece .key 24 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex room [r2]
  exact ⟨_, .refl, by dsimp only; decide, rfl, rfl, (BitVec.add_zero _).symm, rfl, by
    simp [Regs, ProgramCall.making, ProgramCall.ground, ProgramCall.live, put_apply, r2, r3, r4,
      r21, r8, r18, r22, r26], by rv_spots, stored_byte ..⟩

/-- The second one is OP_HASH160. -/
theorem keyHash (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.making src) r) (size : readLE m (C.sp + 180#64) 4 = word l) (short : l ≤ 28) :
    CheckedArrives p ⟨programEntry + 700, r, m⟩ fun t =>
      InsertCall C (C.making src) m 53#64 (programEntry + 734) 0xa9 l t := by
  have r2 := (groundRegs (headRegs hold)).1
  have r19 := makingRegs hold
  refine enterPiece .key 46 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex room [r2, r19, size, X86.Counts.signed (n := l) (by omega),
    X86.Counts.value (n := l) (by omega), Nat.not_lt.mpr short, decide_false,
    Bool.false_eq_true, ↓reduceIte, shifts (n := l) (by omega)]
  exact ⟨_, .refl, by dsimp only; decide, rfl, rfl, (BitVec.add_assoc ..).symm, rfl,
    keepRegs hold (by key_kept), by rv_spots, stored_byte ..⟩

/-- The program is pushed. -/
theorem keyPush (linked : Linked p m) (hold : Regs (C.making src) r) :
    CheckedArrives p ⟨programEntry + 734, r, m⟩ fun t =>
      t.pc = push ∧ t.regs 1 = programEntry + 746 ∧ t.regs 10 = C.sp + 152#64 ∧
      t.regs 11 = C.program ∧ Regs (C.making src) t.regs ∧ t.mem = m := by
  obtain ⟨-, -, -, -, -, -, -, r26⟩ := groundRegs (headRegs hold)
  have r19 := makingRegs hold
  refine enterPiece .key 80 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex linked [r19, r26]
  exact ⟨_, .refl, by dsimp only; decide, rfl, rfl, rfl, keepRegs hold (by key_kept), rfl⟩

/-- The next opcode is OP_EQUALVERIFY. -/
theorem keyVerify (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.making src) r) (result : r 10 = C.sp + 152#64)
    (size : readLE m (C.sp + 180#64) 4 = word l) (short : l ≤ 28) :
    CheckedArrives p ⟨programEntry + 746, r, m⟩ fun t =>
      InsertCall C (C.pushed src) m 54#64 (programEntry + 782) 0x88 l t := by
  have r2 := (groundRegs (headRegs hold)).1
  have at_ : C.sp + 152#64 + 28#64 = C.sp + 180#64 := by
    rw [BitVec.add_assoc]
    rfl
  refine enterPiece .key 92 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex room [r2, result, at_, size, X86.Counts.signed (n := l) (by omega),
    X86.Counts.value (n := l) (by omega), Nat.not_lt.mpr short, decide_false,
    Bool.false_eq_true, ↓reduceIte, shifts (n := l) (by omega)]
  refine ⟨_, .refl, by dsimp only; decide, rfl, rfl, (BitVec.add_assoc ..).symm, rfl, ?_,
    by rv_spots, stored_byte ..⟩
  refine CoreScriptHash.joinRegs (keepRegs hold (by key_kept)) ?_
  simp [Regs, put_apply]

/-- The last one is OP_CHECKSIG. -/
theorem keyCheck (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.pushed src) r) (size : readLE m (C.sp + 180#64) 4 = word l)
    (short : l ≤ 28) :
    CheckedArrives p ⟨programEntry + 782, r, m⟩ fun t =>
      InsertCall C (C.pushed src) m 55#64 (programEntry + 816) 0xac l t := by
  have r2 := (groundRegs (headRegs (headRegs hold))).1
  have r9 := pushedRegs hold
  have at_ : C.sp + 152#64 + 28#64 = C.sp + 180#64 := by
    rw [BitVec.add_assoc]
    rfl
  refine enterPiece .key 128 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex room [r2, r9, at_, size, X86.Counts.signed (n := l) (by omega),
    X86.Counts.value (n := l) (by omega), Nat.not_lt.mpr short, decide_false,
    Bool.false_eq_true, ↓reduceIte, shifts (n := l) (by omega)]
  exact ⟨_, .refl, by dsimp only; decide, rfl, rfl, (BitVec.add_assoc ..).symm, rfl,
    keepRegs hold (by key_kept), by rv_spots, stored_byte ..⟩

end BtcLean.Impl.ISA.RV64.CoreWitness
