import BtcLean.Impl.ISA.RV64.CoreTaprootItemsCode

/-!
  # The key path in the code of RV64 VerifyWitnessProgram

  One remaining item is a signature for the program. The code calls the
  Schnorr check of the checker through its virtual table and keeps the
  result.

  Checked claims:
  * The call gets the checker, the signature, the key, the version for
    Taproot, the execution data and the status pointer.
  * A true result clears the status. Both results go to the release of the
    script.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead readLE storeLE put put_apply)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (keepRegs joinRegs headRegs)
open CoreSpend hiding Linked
open CoreWitness
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {C : ProgramCall} {r : Nat → Word}
  {vec src sig vt fn : Word} {l : Nat}

/-- The slot that the call writes before it jumps. -/
def keySlots : List (Word × Nat) := [(56#64, 8)]

/-- The key path calls the Schnorr check. -/
theorem keyCall (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.marking vec src 1) r) (cell : readLE m (C.sp + 8#64) 8 = C.checker)
    (read : Span p.readable src 16) (even : src.toNat % 8 = 0)
    (away : DisjointRead (C.sp - BitVec.ofNat 64 67696) (67696 + 800) src 16)
    (first : readLE m src 8 = sig) (last : readLE m (src + 8#64) 8 = sig + word l)
    (program : Span p.readable C.program 16) (programEven : C.program.toNat % 8 = 0)
    (programAway : DisjointRead (C.sp - BitVec.ofNat 64 67696) (67696 + 800) C.program 16)
    (data : readLE m C.program 8 = C.data)
    (dataEnd : readLE m (C.program + 8#64) 8 = C.data + word 32)
    (tableRead : DataAccess p.readable C.checker 8) (table : readLE m C.checker 8 = vt)
    (methodRead : DataAccess p.readable (vt + 8#64) 8) (method : readLE m (vt + 8#64) 8 = fn) :
    CheckedArrives p ⟨programEntry + 1014, r, m⟩ fun t =>
      t.pc = fn &&& ~~~1#64 ∧ t.regs 1 = programEntry + 1054 ∧ t.regs 10 = C.checker ∧
      t.regs 11 = sig ∧ t.regs 12 = word l ∧ t.regs 13 = C.data ∧ t.regs 14 = 32 ∧
      t.regs 15 = 2 ∧ t.regs 16 = C.sp + 552#64 ∧ t.regs 17 = C.err ∧
      Regs (C.marking vec src 1) t.regs ∧ Changes (spots C.sp keySlots) m t.mem := by
  obtain ⟨r2, -, -, -, -, r18, r22, r26⟩ := groundRegs (headRegs hold)
  have v0 := first_access read even 8 (by decide) (by decide)
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have g0 : DisjointRead (C.sp - BitVec.ofNat 64 67696) (67696 + 800) src 8 :=
    fun i lt => away i (by omega)
  have g8 := away.field 8 8 (by decide)
  have p0 := first_access program programEven 8 (by decide) (by decide)
  have p8 := field_access program programEven 8#64 8 (by decide) (by decide)
  have h0 : DisjointRead (C.sp - BitVec.ofNat 64 67696) (67696 + 800) C.program 8 :=
    fun i lt => programAway i (by omega)
  have h8 := programAway.field 8 8 (by decide)
  refine enterPiece .key 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex room [r2, r18, r22, r26, cell, first, last, data, dataEnd, table, method,
    X86.Counts.distance, X86.StackReads.foreign g0, X86.StackReads.foreign g8,
    X86.StackReads.foreign h0, X86.StackReads.foreign h8]
  exact ⟨_, .refl, rfl, by simp [put_apply]; decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    keepRegs hold (by simp [ProgramCall.marking, ProgramCall.ground, ProgramCall.live,
      put_apply]), by rv_spots⟩

/-- The result of the check is kept. A true result clears the status. -/
theorem keyResume (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.marking vec src 1) r) (ok : Bool) (result : r 10 = if ok then 1 else 0)
    (field : readLE m (C.sp + 180#64) 4 = 0) (some : C.err ≠ 0)
    (own : DataAccess p.writable C.err 4) :
    CheckedArrives p ⟨programEntry + 1054, r, m⟩ fun t =>
      t.pc = programEntry + 262 ∧ Regs (C.leaving (if ok then 1 else 0)) t.regs ∧
      t.regs 14 = 0 ∧ t.mem = if ok then storeLE 4 m C.err 0 else m := by
  obtain ⟨r2, r3, r4, r21, -, r18, -⟩ := groundRegs (headRegs hold)
  have present : (C.err == 0#64) = false := by simpa using some
  refine enterPiece .key 40 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  cases ok
  · rv_steps 1 code ex room [r2, result, field, X86.Counts.signed (n := 0) (by decide),
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    exact ⟨_, .refl, by dsimp only; decide, by
      simp [Regs, ProgramCall.leaving, ProgramCall.live, put_apply, r2, r3, r4, r21],
      by simp [put_apply], rfl⟩
  · rv_steps 1 code ex room [r2, result, field, X86.Counts.signed (n := 0) (by decide),
      show ((1#64 : Word) == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [r18, present, Bool.false_eq_true, ↓reduceIte]
    rv_steps 2 code ex linked [r18]
    exact ⟨_, .refl, by dsimp only; decide, by
      simp [Regs, ProgramCall.leaving, ProgramCall.live, put_apply, r2, r3, r4, r21],
      by simp [put_apply], rfl⟩

end BtcLean.Impl.ISA.RV64.CoreTaproot
