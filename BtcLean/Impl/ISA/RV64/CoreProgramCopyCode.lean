import BtcLean.Impl.ISA.ByteCopy
import BtcLean.Impl.ISA.RV64.CoreCounts
import BtcLean.Impl.ISA.RV64.CoreProgramCallCode

/-!
  # RV64 VerifyWitnessProgram copies the witness script

  The last witness item is the script. A script of at most 28 bytes stays in
  the temporary object. A longer one gets a block from malloc.

  Checked claims:
  * The request has the size of the item.
  * The size is stored, and every byte is copied.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead readLE storeLE put put_apply)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (keepRegs joinRegs headRegs)
open CoreSpend hiding Linked
open Program
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {C : ProgramCall} {r : Nat → Word}
  {src a q : Word} {n l i cap : Nat}

/-- The registers of the copy: the start and the end of the item and its
length. -/
def ProgramCall.copying (C : ProgramCall) (src : Word) (n : Nat) (a : Word) (l : Nat) :
    List (Nat × Word) := C.main src n ++ [(9, a), (25, a + word l), (23, word l)]

/-- During the request the size and the inline limit are in registers as
well. -/
def ProgramCall.asking (C : ProgramCall) (src : Word) (n : Nat) (a : Word) (l : Nat) :
    List (Nat × Word) := C.copying src n a l ++ [(24, word l), (27, 28)]

/-- The registers of the copy one by one. -/
private theorem copyRegs (h : Regs (C.copying src n a l) r) :
    r 9 = a ∧ r 25 = a + word l ∧ r 23 = word l := by
  have more : Regs [(9, a), (25, a + word l), (23, word l)] r :=
    fun v mem => h v (List.mem_append_right _ mem)
  simpa [Regs] using more

/-- Every callee keeps the registers of the request. -/
theorem askingOwn : ∀ v ∈ C.asking src n a l, v.1 ∈ CoreSha.saved ∨ v = (2, C.sp) := by
  intro v mem
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    · exact mainOwn v mem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> simp [CoreSha.saved]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [CoreSha.saved]

/-- Show that a step keeps the registers of the copy. -/
local macro "copy_kept" : tactic => `(tactic| simp [ProgramCall.copying, ProgramCall.main,
  ProgramCall.ground, ProgramCall.live, put_apply])

/-- The temporary object. -/
def tempSlot : List (Word × Nat) := [(184#64, 32)]

/-- The last item is found. Its length decides between the inline copy and a
request. -/
theorem lastItem (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.main src (n + 1)) r) (read : Span p.readable (src + word (24 * n)) 24)
    (even : (src + word (24 * n)).toNat % 8 = 0)
    (away : DisjointRead (C.sp - BitVec.ofNat 64 67696) (67696 + 800) (src + word (24 * n)) 24)
    (first : readLE m (src + word (24 * n)) 8 = a)
    (last : readLE m (src + word (24 * n) + 8#64) 8 = a + word l) (small : l ≤ 4000000) :
    CheckedArrives p ⟨programEntry + 418, r, m⟩ fun t =>
      Changes (spots C.sp tempSlot) m t.mem ∧ t.regs 24 = word l ∧
      Regs (C.asking src (n + 1) a l) t.regs ∧
      if l ≤ 28 then t.pc = programEntry + 674
      else t.pc = (HeapService.malloc).base ∧ t.regs 1 = programEntry + 470 ∧
        t.regs 10 = word l := by
  have r2 := (groundRegs (headRegs hold)).1
  have r22 := (groundRegs (headRegs hold)).2.2.2.2.2.2.1
  have r20 := (mainSizes hold).2
  have v0 := first_access read even 8 (by decide) (by decide)
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have g0 : DisjointRead (C.sp - BitVec.ofNat 64 67696) (67696 + 800) (src + word (24 * n)) 8 :=
    fun i lt => away i (by omega)
  have g8 := away.field 8 8 (by decide)
  have at_ : word (24 * (n + 1)) + (18446744073709551592#64 + src) = src + word (24 * n) := by
    rw [Nat.mul_add_one, ← X86.Counts.add, BitVec.add_assoc (word (24 * n)),
      ← BitVec.add_assoc (word 24), show (word 24 + 18446744073709551592#64 : Word) = 0#64 by
        decide, BitVec.zero_add, BitVec.add_comm]
  have at8 : word (24 * (n + 1)) + (18446744073709551592#64 + (src + 8#64)) =
      src + (word (24 * n) + 8#64) := by
    rw [← BitVec.add_assoc _ src, ← BitVec.add_assoc, at_, BitVec.add_assoc]
  have value := X86.Counts.value (n := l) (by omega)
  have sign := X86.Counts.signed (n := l) (by omega)
  rw [BitVec.add_assoc] at last v8
  rw [show src + word (24 * n) + BitVec.ofNat 64 8 = src + (word (24 * n) + 8#64) from
    BitVec.add_assoc ..] at g8
  refine enterPiece .copy 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex room [r2, r20, r22, at_, at8, first, last, X86.Counts.distance, sign, value,
    X86.StackReads.foreign g0, X86.StackReads.foreign g8]
  have regs : Regs (C.asking src (n + 1) a l) (put (put (put (put (put (put (put r 17
      (word (24 * (n + 1)) + 18446744073709551592#64)) 17 (src + word (24 * n))) 9 a) 25
        (a + word l)) 27 28#64) 23 (word l)) 24 (word l)) := by
    refine joinRegs (joinRegs (keepRegs hold (by copy_kept)) ?_) ?_ <;> simp [Regs, put_apply]
  by_cases short : l ≤ 28
  · simp only [short, decide_true, ↓reduceIte]
    exact ⟨_, .refl, by rv_spots, rfl, regs, by dsimp only; decide⟩
  · simp only [short, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [r2, shifts (n := l) (by omega)]
    exact ⟨_, .refl, by rv_spots, rfl, keepRegs regs (by simp [ProgramCall.asking,
      ProgramCall.copying, ProgramCall.main, ProgramCall.ground, ProgramCall.live, put_apply]),
      by dsimp only [HeapService.base]; decide, rfl, rfl⟩

/-- A short script stays in the temporary object. -/
theorem itemInline (linked : Linked p m) (hold : Regs (C.asking src n a l) r) :
    CheckedArrives p ⟨programEntry + 674, r, m⟩ fun t => t.pc = programEntry + 484 ∧
      t.regs 10 = C.sp + 184#64 ∧ t.regs 24 = word l ∧ Regs (C.copying src n a l) t.regs ∧
      t.mem = m := by
  have old := headRegs hold
  have r2 := (groundRegs (headRegs (headRegs old))).1
  have r24 : r 24 = word l := hold (24, word l) (List.mem_append_right _ (by simp))
  refine enterPiece .key 20 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r2]
  exact ⟨_, .refl, by dsimp only; decide, rfl, r24, keepRegs old (by copy_kept), rfl⟩

/-- The block and its size are stored. -/
theorem itemGranted (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.asking src n a l) r) (some : r 10 ≠ 0) (large : 28 < l) (small : l ≤ 4000000) :
    CheckedArrives p ⟨programEntry + 470, r, m⟩ fun t => t.pc = programEntry + 484 ∧
      t.regs 10 = r 10 ∧ t.regs 24 = word (l + 29) ∧ Regs (C.copying src n a l) t.regs ∧
      Changes (spots C.sp tempSlot) m t.mem ∧
      Cells t.mem C.sp [(184#64, 8, r 10), (192#64, 4, word l)] := by
  have old := headRegs hold
  have r2 := (groundRegs (headRegs (headRegs old))).1
  have r24 : r 24 = word l := hold (24, word l) (List.mem_append_right _ (by simp))
  have r27 : r 27 = 28 := hold (27, _) (by simp [ProgramCall.asking])
  have none : (r 10 == 0#64) = false := by simpa using some
  have sign : ((word l + 29#64).truncate 32).signExtend 64 = word (l + 29) := by
    rw [show (29#64 : Word) = word 29 from rfl, X86.Counts.add, X86.Counts.signed (by omega)]
  have value := X86.Counts.value (n := l + 29) (by omega)
  refine enterPiece .copy 52 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [none, Bool.false_eq_true, ↓reduceIte]
  rv_steps 3 code ex room [r2, r24, r27, sign, value, show ¬l + 29 ≤ 28 by omega, decide_false,
    Bool.false_eq_true, ↓reduceIte] 66
  refine ⟨_, .refl, by dsimp only; decide, rfl, rfl, keepRegs old (by copy_kept), by rv_spots, ?_⟩
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  rv_norm [X86.Counts.low (n := l) (by omega), and_self]

/-- The size word is stored. -/
private theorem itemStart (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.copying src n a l) r) (into : r 10 = q) (small : l ≤ 4000000) :
    CheckedArrives p ⟨programEntry + 484, r, m⟩ fun t =>
      t.mem = storeLE 4 m (C.sp + 212#64) (r 24) ∧ Regs (C.main src n) t.regs ∧
      if l = 0 then t.pc = programEntry + 530
      else t.pc = programEntry + 496 ∧ t.regs 15 = a ∧ t.regs 10 = q ∧
        t.regs 13 = q + word l := by
  have r2 := (groundRegs (headRegs (headRegs hold))).1
  obtain ⟨r9, r25, r23⟩ := copyRegs hold
  refine enterPiece .copy 66 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  by_cases none : l = 0
  · have test : (a == a + word l) = true := by simp [none, word]
    rv_steps 1 code ex room [r2]
    rv_steps 1 code ex room [r9, r25, test, ↓reduceIte]
    exact ⟨_, .refl, rfl, keepRegs (headRegs hold) (by copy_kept),
      Eq.mpr (ite_eq_left none) (by dsimp only; decide)⟩
  · have test : (a == a + word l) = false := by
      rw [Bool.beq_comm]
      exact X86.Counts.differ a (by omega) (by omega)
    rv_steps 1 code ex room [r2]
    rv_steps 1 code ex room [r9, r25, test, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [r9, r23, into] 78
    exact ⟨_, .refl, rfl, keepRegs (headRegs hold) (by copy_kept),
      Eq.mpr (ite_eq_right none) ⟨by dsimp only; decide, rfl, into, rfl⟩⟩

/-- One byte is copied. -/
private theorem itemByte (linked : Linked p m) (hold : Regs (C.main src n) r)
    (r15 : r 15 = a + word i) (r10 : r 10 = q + word i) (r13 : r 13 = q + word l)
    (small : l ≤ 4000000) (lt : i < l) (read : Span p.readable (a + word i) 1)
    (write : Span p.writable (q + word i) 1) :
    CheckedArrives p ⟨programEntry + 496, r, m⟩ fun t =>
      t.pc = programEntry + (if i + 1 = l then 512 else 496) ∧ Regs (C.main src n) t.regs ∧
      t.regs 15 = a + word (i + 1) ∧ t.regs 10 = q + word (i + 1) ∧
      t.regs 13 = q + word l ∧ t.mem = storeLE 1 m (q + word i) (readLE m (a + word i) 1) := by
  have next (b : Word) : b + (word i + 1#64) = b + word (i + 1) :=
    congrArg (b + ·) (X86.Counts.add i 1)
  have load : DataAccess p.readable (a + word i) 1 := ⟨Nat.mod_one _, read⟩
  have store : DataAccess p.writable (q + word i) 1 := ⟨Nat.mod_one _, write⟩
  have test : (q + word l == q + word (i + 1)) = decide (i + 1 = l) := by
    rw [Bool.beq_comm, ← X86.Counts.same (n := i + 1) (k := l) (by omega) (by omega),
      Bool.eq_iff_iff]
    simp
  refine enterPiece .copy 78 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r15, r10, BitVec.add_zero]
  rv_steps 1 code ex linked [r13, next, test, bne]
  refine ⟨_, .refl, ?_, keepRegs hold (by copy_kept), rfl, rfl, r13, rfl⟩
  by_cases last : i + 1 = l
  · simp only [last, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    decide
  · simp only [last, decide_false, Bool.not_false, ↓reduceIte]
    decide

/-- The byte loaded into a register is stored unchanged. -/
private theorem byte_low (heap : Memory) (a : Word) :
    ((readLE heap a 1).truncate 8 : BitVec 8) = heap a := by
  rw [Btcd.RiscV.readByte]
  simp

/-- From a nonempty script the loop reaches its end with a complete copy. -/
private theorem itemLoop (linked : Linked p m) (hold : Regs (C.main src n) r) (r15 : r 15 = a)
    (r10 : r 10 = q) (r13 : r 13 = q + word l) (small : l ≤ 4000000) (pos : l ≠ 0)
    (read : Span p.readable a l) (write : Span p.writable q l) (apart : DisjointRead q l a l) :
    CheckedArrives p ⟨programEntry + 496, r, m⟩ fun t =>
      t.pc = programEntry + 512 ∧ Regs (C.main src n) t.regs ∧ ByteCopy m t.mem q a l l := by
  suffices ∀ i ≤ l, ∃ t, CheckedTrace p ⟨programEntry + 496, r, m⟩ t ∧
      t.pc = programEntry + (if i = l then 512 else 496) ∧ Regs (C.main src n) t.regs ∧
      ByteCopy m t.mem q a l i ∧ t.regs 15 = a + word i ∧ t.regs 10 = q + word i ∧
      t.regs 13 = q + word l by
    obtain ⟨t, path, pc, regs, copied, -⟩ := this l le_rfl
    rw [ite_eq_left rfl] at pc
    exact ⟨t, path, pc, regs, copied⟩
  intro i bound
  induction i with
  | zero =>
    refine ⟨_, .refl, ?_, hold, .start, by simpa [word] using r15, by simpa [word] using r10, r13⟩
    rw [ite_eq_right (by omega)]
  | succ i ih =>
    obtain ⟨⟨c, g, heap⟩, path, pc, regs, copied, g15, g10, g13⟩ := ih (by omega)
    rw [ite_eq_right (by omega)] at pc
    dsimp only at *
    subst pc
    have own : ∀ r ∈ [(q, l)], Span p.writable r.1 r.2 := List.forall_mem_singleton.mpr write
    obtain ⟨t, step, pc', regs', t15, t10, t13, mem⟩ := itemByte
      (linked.changes copied.changes own) regs g15 g10 g13 small (by omega)
      (read.field i 1 (by omega)) (write.field i 1 (by omega))
    refine ⟨t, path.trans step, pc', regs', ?_, t15, t10, t13⟩
    rw [mem]
    exact copied.step (by omega) (by omega) apart _ (byte_low ..)

/-- The old script is inline, so nothing is released. -/
private theorem itemDone (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.main src n) r) (inline : readLE m (C.sp + 180#64) 4 = 0) :
    CheckedArrives p ⟨programEntry + 512, r, m⟩ fun t =>
      t.pc = programEntry + 530 ∧ Regs (C.main src n) t.regs ∧ t.mem = m := by
  have r2 := (groundRegs (headRegs hold)).1
  refine enterPiece .copy 94 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, inline]
  exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by copy_kept), rfl⟩

/-- The size is stored and all bytes are copied. -/
theorem itemFill (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.copying src n a l) r) (into : r 10 = q) (small : l ≤ 4000000)
    (inline : readLE m (C.sp + 180#64) 4 = 0) (read : Span p.readable a l)
    (write : Span p.writable q l) (apart : DisjointRead q l a l)
    (away : Apart (q, l) (C.sp + 180#64, 4)) :
    CheckedArrives p ⟨programEntry + 484, r, m⟩ fun t =>
      t.pc = programEntry + 530 ∧ Regs (C.main src n) t.regs ∧
      ByteCopy (storeLE 4 m (C.sp + 212#64) (r 24)) t.mem q a l l := by
  obtain ⟨t, path, same, regs, rest⟩ := itemStart linked room hold into small
  have linkedT := linked.trace path
  obtain ⟨pcU, g, heap⟩ := t
  dsimp only at *
  subst same
  by_cases none : l = 0
  · rw [ite_eq_left none] at rest
    subst none
    exact ⟨_, path, rest, regs, .start⟩
  · rw [ite_eq_right none] at rest
    obtain ⟨rfl, g15, g10, g13⟩ := rest
    obtain ⟨u, path2, pcU, regsU, copied⟩ := itemLoop linkedT regs g15 g10 g13 small none read
      write apart
    have linkedU := linkedT.trace path2
    have inlineU : readLE u.mem (C.sp + 180#64) 4 = 0 := by
      rw [copied.changes.read (Clear.apart (r := (C.sp + 180#64, 4))
        (List.forall_mem_singleton.mpr away))]
      rv_norm [inline]
    obtain ⟨pcW, g', heap2⟩ := u
    dsimp only at *
    subst pcU
    obtain ⟨w, path3, pcW, regsW, same⟩ := itemDone linkedU room regsU inlineU
    exact ⟨w, path.trans (path2.trans path3), pcW, regsW, same ▸ copied⟩

end BtcLean.Impl.ISA.RV64.CoreWitness
