import BtcLean.Impl.ISA.ByteCopy
import BtcLean.Impl.ISA.RV64.CoreTaprootCommitCode

/-!
  # RV64 VerifyWitnessProgram copies the tapscript

  The tapscript is the item before the control block. A script of at most 28
  bytes stays in the temporary object at offset 344. A longer one gets a
  block from malloc.

  Checked claims:
  * The request has the size of the script.
  * The size is stored, and every byte is copied.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead readLE storeLE put put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (keepRegs joinRegs headRegs)
open CoreSpend hiding Linked
open CoreWitness
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {C : ProgramCall} {r : Nat → Word}
  {vec src control a q : Word} {c l i cap : Nat}

/-- The registers from the copy to the call: those that every path keeps,
the count and the witness. -/
def _root_.BtcLean.Impl.ISA.RV64.CoreWitness.ProgramCall.running (C : ProgramCall)
    (vec src : Word) (c : Nat) : List (Nat × Word) :=
  C.live ++ [(8, C.flags), (18, C.err), (22, src), (19, word c), (9, vec)]

/-- During the copy the bounds of the script, its length and the inline limit
are in registers as well. -/
def _root_.BtcLean.Impl.ISA.RV64.CoreWitness.ProgramCall.fetching (C : ProgramCall)
    (vec src : Word) (c : Nat) (a : Word) (l : Nat) : List (Nat × Word) :=
  C.running vec src c ++ [(23, a), (25, a + word l), (24, word l), (26, 28)]

/-- In the loop only the end of the script is left. -/
def _root_.BtcLean.Impl.ISA.RV64.CoreWitness.ProgramCall.filling (C : ProgramCall)
    (vec src : Word) (c : Nat) (stop : Word) : List (Nat × Word) :=
  C.running vec src c ++ [(25, stop)]

/-- Every callee keeps them. -/
theorem fetchingOwn : ∀ v ∈ C.fetching vec src c a l, v.1 ∈ CoreSha.saved ∨ v = (2, C.sp) := by
  simp [ProgramCall.fetching, ProgramCall.running, ProgramCall.live, CoreSha.saved]

/-- The registers one by one. -/
theorem runningRegs (h : Regs (C.running vec src c) r) :
    r 2 = C.sp ∧ r 8 = C.flags ∧ r 18 = C.err ∧ r 22 = src ∧ r 19 = word c ∧ r 9 = vec := by
  refine ⟨h (2, _) ?_, h (8, _) ?_, h (18, _) ?_, h (22, _) ?_, h (19, word c) ?_, h (9, _) ?_⟩ <;>
    simp [ProgramCall.running, ProgramCall.live]

/-- The registers of the copy one by one. -/
private theorem fetchRegs (h : Regs (C.fetching vec src c a l) r) :
    r 2 = C.sp ∧ r 23 = a ∧ r 25 = a + word l ∧ r 24 = word l ∧ r 26 = 28 := by
  refine ⟨h (2, _) ?_, h (23, _) ?_, h (25, _) ?_, h (24, word l) ?_, h (26, _) ?_⟩ <;>
    simp [ProgramCall.fetching, ProgramCall.running, ProgramCall.live]

/-- Show that a step keeps the registers of the copy. -/
local macro "fetch_kept" : tactic => `(tactic| simp [ProgramCall.filling, ProgramCall.running,
  ProgramCall.live, put_apply])

/-- The temporary object. -/
def tapSlot : List (Word × Nat) := [(344#64, 32)]

/-- The script is found. Its length decides between the inline copy and a
request. -/
theorem tapOpen {script : Word} (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.committing vec src c script control) r)
    (read : Span p.readable script 16) (even : script.toNat % 8 = 0) (away : Far C.sp script 16)
    (first : readLE m script 8 = a) (last : readLE m (script + 8#64) 8 = a + word l)
    (small : l ≤ 4000000) :
    CheckedArrives p ⟨programEntry + 1542, r, m⟩ fun t =>
      Changes (spots C.sp tapSlot) m t.mem ∧ Regs (C.fetching vec src c a l) t.regs ∧
      if l ≤ 28 then t.pc = programEntry + 1630
      else t.pc = (HeapService.malloc).base ∧ t.regs 1 = programEntry + 1590 ∧
        t.regs 10 = word l := by
  obtain ⟨r2, -, -, r24, -⟩ := committingRegs hold
  have v0 := first_access read even 8 (by decide) (by decide)
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have g0 : Far C.sp script 8 := fun i lt => away i (by omega)
  have g8 := away.field 8 8 (by decide)
  have value := X86.Counts.value (n := l) (by omega)
  have sign := X86.Counts.signed (n := l) (by omega)
  have base : Regs (C.running vec src c) r := fun v mem => hold v (by
    simp only [ProgramCall.running, ProgramCall.committing, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at mem ⊢
    tauto)
  refine enterPiece .leaf 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex room [r2, r24, first, last, X86.Counts.distance, sign, value,
    X86.StackReads.foreign g0, X86.StackReads.foreign g8]
  by_cases short : l ≤ 28
  · simp only [short, decide_true, ↓reduceIte]
    refine ⟨_, .refl, by rv_spots, ?_, by dsimp only; decide⟩
    refine joinRegs (keepRegs base (by fetch_kept)) ?_
    simp [Regs, put_apply]
  · simp only [short, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [r2, shifts (n := l) (by omega)]
    refine ⟨_, .refl, by rv_spots, ?_, by dsimp only [HeapService.base]; decide, rfl, rfl⟩
    refine joinRegs (keepRegs base (by fetch_kept)) ?_
    simp [Regs, put_apply]

/-- A short script stays in the temporary object. -/
theorem tapInline (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.fetching vec src c a l) r) :
    CheckedArrives p ⟨programEntry + 1630, r, m⟩ fun t => t.pc = programEntry + 1612 ∧
      Regs (C.filling vec src c (a + word l)) t.regs ∧ t.regs 14 = a ∧
      t.regs 15 = C.sp + 344#64 ∧ t.mem = storeLE 4 m (C.sp + 372#64) (word l) := by
  obtain ⟨r2, r23, r25, r24, -⟩ := fetchRegs hold
  refine enterPiece .leaf 88 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r2]
  rv_steps 2 code ex room [r2, r23, r24] 70
  exact ⟨_, .refl, by dsimp only; decide, joinRegs (keepRegs (headRegs hold) (by fetch_kept))
    (by simp [Regs, put_apply, r25]), rfl, rfl, rfl⟩

/-- A longer script goes into the block from malloc. -/
theorem tapGranted (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.fetching vec src c a l) r) (some : r 10 ≠ 0) (large : 28 < l)
    (small : l ≤ 4000000) :
    CheckedArrives p ⟨programEntry + 1590, r, m⟩ fun t => t.pc = programEntry + 1612 ∧
      Regs (C.filling vec src c (a + word l)) t.regs ∧ t.regs 14 = a ∧ t.regs 15 = r 10 ∧
      Changes (spots C.sp tapSlot) m t.mem ∧
      Cells t.mem C.sp [(344#64, 8, r 10), (352#64, 4, word l), (372#64, 4, word (l + 29))] := by
  obtain ⟨r2, r23, r25, r24, r26⟩ := fetchRegs hold
  have none : (r 10 == 0#64) = false := by simpa using some
  have sign : ((word l + 29#64).truncate 32).signExtend 64 = word (l + 29) := by
    rw [show (29#64 : Word) = word 29 from rfl, X86.Counts.add, X86.Counts.signed (by omega)]
  have value := X86.Counts.value (n := l + 29) (by omega)
  refine enterPiece .leaf 48 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [none, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex room [r2, r24]
  rv_steps 1 code ex room [r2, r24]
  rv_steps 1 code ex room [r24, r26, sign, value, show ¬l + 29 ≤ 28 by omega, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  rv_steps 2 code ex room [r2, r23] 70
  refine ⟨_, .refl, by dsimp only; decide, joinRegs (keepRegs (headRegs hold) (by fetch_kept))
    (by simp [Regs, put_apply, r25]), rfl, rfl, by rv_spots, ?_⟩
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  rv_norm [X86.Counts.low (n := l) (by omega), X86.Counts.low (n := l + 29) (by omega), and_self]

/-- One byte is copied. -/
private theorem tapByte (linked : Linked p m)
    (hold : Regs (C.filling vec src c (a + word l)) r) (r14 : r 14 = a + word i)
    (r15 : r 15 = q + word i) (small : l ≤ 4000000) (lt : i < l)
    (read : Span p.readable (a + word i) 1) (write : Span p.writable (q + word i) 1) :
    CheckedArrives p ⟨programEntry + 1612, r, m⟩ fun t =>
      t.pc = programEntry + 1612 ∧ Regs (C.filling vec src c (a + word l)) t.regs ∧
      t.regs 14 = a + word (i + 1) ∧ t.regs 15 = q + word (i + 1) ∧
      t.mem = storeLE 1 m (q + word i) (readLE m (a + word i) 1) := by
  have r25 : r 25 = a + word l := hold (25, _) (by simp [ProgramCall.filling])
  have next (b : Word) : b + (word i + 1#64) = b + word (i + 1) :=
    congrArg (b + ·) (X86.Counts.add i 1)
  have load : DataAccess p.readable (a + word i) 1 := ⟨Nat.mod_one _, read⟩
  have store : DataAccess p.writable (q + word i) 1 := ⟨Nat.mod_one _, write⟩
  have test : (a + word l == a + word i) = false := by
    have := X86.Counts.same (n := l) (k := i) (by omega) (by omega)
    rw [Bool.eq_false_iff, ne_eq, beq_iff_eq, BitVec.add_right_inj]
    intro same
    rw [same, beq_self_eq_true] at this
    have := of_decide_eq_true this.symm
    omega
  refine enterPiece .leaf 70 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r25, r14, test, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex linked [r14, r15, next, BitVec.add_zero]
  rv_steps 1 code ex linked [r14, r15, next]
  exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by fetch_kept), rfl, rfl, rfl⟩

/-- The byte loaded into a register is stored unchanged. -/
private theorem byte_low (heap : Memory) (a : Word) :
    ((readLE heap a 1).truncate 8 : BitVec 8) = heap a := by
  rw [Btcd.RiscV.readByte]
  simp

/-- The loop reaches its end with a complete copy. -/
theorem tapLoop (linked : Linked p m) (hold : Regs (C.filling vec src c (a + word l)) r)
    (r14 : r 14 = a) (r15 : r 15 = q) (small : l ≤ 4000000)
    (read : Span p.readable a l) (write : Span p.writable q l) (apart : DisjointRead q l a l) :
    CheckedArrives p ⟨programEntry + 1612, r, m⟩ fun t =>
      t.pc = programEntry + 1634 ∧ Regs (C.running vec src c) t.regs ∧
      ByteCopy m t.mem q a l l := by
  have own : ∀ r ∈ [(q, l)], Span p.writable r.1 r.2 := List.forall_mem_singleton.mpr write
  suffices ∀ i ≤ l, ∃ t, CheckedTrace p ⟨programEntry + 1612, r, m⟩ t ∧
      t.pc = programEntry + 1612 ∧ Regs (C.filling vec src c (a + word l)) t.regs ∧
      ByteCopy m t.mem q a l i ∧ t.regs 14 = a + word i ∧ t.regs 15 = q + word i by
    obtain ⟨⟨pcU, g, heap⟩, path, pc, regs, copied, g14, -⟩ := this l le_rfl
    dsimp only at *
    subst pc
    have r25 : g 25 = a + word l := regs (25, _) (by simp [ProgramCall.filling])
    have last : CheckedArrives p ⟨programEntry + 1612, g, heap⟩ fun t =>
        t.pc = programEntry + 1634 ∧ t.regs = g ∧ t.mem = heap := by
      refine enterPiece .leaf 70 (linked.changes copied.changes own) (by decide) fun code ex => ?_
      simp only [Piece.image] at code ex
      rv_steps 1 code ex linked [r25, g14, beq_self_eq_true, ↓reduceIte]
      exact ⟨_, .refl, by dsimp only; decide, rfl, rfl⟩
    obtain ⟨t, path', pcT, rfl, rfl⟩ := last
    exact ⟨t, path.trans path', pcT, headRegs regs, copied⟩
  intro i bound
  induction i with
  | zero =>
    exact ⟨_, .refl, rfl, hold, .start, by simpa [word] using r14, by simpa [word] using r15⟩
  | succ i ih =>
    obtain ⟨⟨pcU, g, heap⟩, path, pc, regs, copied, g14, g15⟩ := ih (by omega)
    dsimp only at *
    subst pc
    obtain ⟨t, step, pc', regs', t14, t15, mem⟩ := tapByte
      (linked.changes copied.changes own) regs g14 g15 small (by omega)
      (read.field i 1 (by omega)) (write.field i 1 (by omega))
    refine ⟨t, path.trans step, pc', regs', ?_, t14, t15⟩
    rw [mem]
    exact copied.step (by omega) (by omega) apart _ (byte_low ..)

end BtcLean.Impl.ISA.RV64.CoreTaproot
