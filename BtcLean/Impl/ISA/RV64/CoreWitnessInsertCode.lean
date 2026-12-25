import BtcLean.Impl.ISA.RV64.CoreInsertTail
import BtcLean.Impl.ISA.RV64.CoreProgramEnterCode

/-!
  # The insertion of one byte into a short script on RV64

  VerifyWitnessProgram has its own copy of prevector::insert. It is called
  at the end of a script that fits in its object, so nothing moves and no
  storage is requested. The offsets are relative to the caller's stack
  pointer.

  Checked claims:
  * The byte goes behind the others and the size field counts it.
  * The caller's registers are restored.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (keepRegs joinRegs headRegs)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The entry of the insertion. -/
abbrev insertEntry : Word := coreRV64ScriptInsertBase

variable {p : Permissions} {m : Memory} {r g : Nat → Word}
  {sp cell back guard src obj loc : Word} {n : Nat}

/-- The table entry of the stack guard, relative to the function. -/
theorem insertionGuard : coreRV64ScriptInsertBase + 7064868#64 = guardSlot := by decide

/-- What the insertion saves below the caller's stack pointer. -/
def insertCells (g : Nat → Word) (guard back : Word) : List (Word × Nat × Word) :=
  [(18446744073709551544#64, 8, guard), (18446744073709551552#64, 8, g 22),
    (18446744073709551560#64, 8, g 21), (18446744073709551568#64, 8, g 20),
    (18446744073709551576#64, 8, g 19), (18446744073709551584#64, 8, g 18),
    (18446744073709551592#64, 8, g 9), (18446744073709551600#64, 8, g 8),
    (18446744073709551608#64, 8, back)]

/-- The registers of the insertion: the object, the byte and its new place.
The registers after them belong to the caller. -/
def insertRegs (g : Nat → Word) (sp cell obj src loc : Word) : List (Nat × Word) :=
  [(2, sp + 18446744073709551536#64), (8, obj), (20, src), (19, loc), (21, cell), (3, g 3),
    (4, g 4), (23, g 23), (24, g 24), (25, g 25), (26, g 26), (27, g 27)]

/-- The registers one by one. -/
theorem insertRegs_all (h : Regs (insertRegs g sp cell obj src loc) r) :
    r 2 = sp + 18446744073709551536#64 ∧ r 8 = obj ∧ r 20 = src ∧ r 19 = loc ∧ r 21 = cell ∧
      r 3 = g 3 ∧ r 4 = g 4 ∧ r 23 = g 23 ∧ r 24 = g 24 ∧ r 25 = g 25 ∧ r 26 = g 26 ∧
      r 27 = g 27 := by
  simpa [Regs, insertRegs] using h

/-- A short script needs no move. -/
theorem insertBegin (linked : Linked p m) (room : Room p 67696 800 0 sp) (top : r 2 = sp)
    (kept : ∀ j ∈ CoreSha.saved, r j = g j) (link : r 1 = back)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 67696) (67696 + 800) cell guard)
    (dst : r 10 = sp + 152#64) (at_ : r 11 = sp + 152#64 + word n) (byte : r 12 = src)
    (field : readLE m (sp + 180#64) 4 = word n) (short : n < 28) :
    CheckedArrives p ⟨insertEntry, r, m⟩ fun t =>
      t.pc = (HeapService.move).base ∧ t.regs 1 = insertEntry + 110 ∧ t.regs 12 = 0 ∧
      Regs (insertRegs g sp cell (sp + 152#64) src (sp + 152#64 + word n)) t.regs ∧
      Changes (spots sp [(18446744073709551544#64, 72)]) m t.mem ∧
      Cells t.mem sp (insertCells g guard back) := by
  have ex := (linked .insert).2
  have code := (linked .insert).1
  simp only [Code.base, Code.image] at code ex
  rw [saved_all] at kept
  obtain ⟨k3, k4, k8, k9, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := kept
  have s1 := seen.slotRead
  have s2 := seen.read
  have value := X86.Counts.value (n := n) (by omega)
  have sign := X86.Counts.signed (n := n) (by omega)
  have some : (word n == 28#64) = false := by
    have := X86.Counts.same (n := n) (k := 28) (by omega) (by decide)
    rw [show word 28 = 28#64 from rfl] at this
    rw [this]; simp; omega
  have at' : r 11 = sp + (152#64 + word n) := at_.trans (BitVec.add_assoc ..)
  have distance : sp + (152#64 + (word n + -(sp + 152#64))) = word n := by
    rw [show sp + (152#64 + (word n + -(sp + 152#64))) =
      word n + (sp + 152#64 - (sp + 152#64)) by grind, BitVec.sub_self, BitVec.add_zero]
  rw [show insertEntry = coreRV64ScriptInsertBase + 0 by decide]
  rv_walk code ex room [top, insertionGuard, dst, at', byte, field, value, sign, some,
    seen.slot, seen.value, distance, BitVec.add_right_neg,
    X86.StackReads.foreign seen.slotGap, X86.StackReads.foreign seen.gap, Nat.not_lt.mpr short.le]
  refine ⟨_, .refl, by dsimp only [HeapService.base]; decide, rfl, rfl, ?_, by rv_spots, ?_⟩
  · simp [Regs, insertRegs, put_apply, k3, k4, k23, k24, k25, k26, k27]
  · simp only [Cells, insertCells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true]
    rv_norm [k8, k9, k18, k19, k20, k21, k22, link, and_self]

/-- The byte is counted and stored. -/
theorem insertByte (linked : Linked p m) (room : Room p 67696 800 0 sp)
    (hold : Regs (insertRegs g sp cell (sp + 152#64) src loc) r)
    (byte : Span p.readable src 1) (new : Span p.writable loc 1)
    (field : readLE m (sp + 180#64) 4 = word n) (small : n + 1 < 2 ^ 31) :
    CheckedArrives p ⟨insertEntry + 110, r, m⟩ fun t => t.pc = insertEntry + 124 ∧
      Regs (insertRegs g sp cell (sp + 152#64) src loc) t.regs ∧ ∃ v : Word,
      v.truncate 8 = storeLE 4 m (sp + 180#64) (word (n + 1)) src ∧
      t.mem = storeLE 1 (storeLE 4 m (sp + 180#64) (word (n + 1))) loc v := by
  obtain ⟨r2, r8, r20, r19, -⟩ := insertRegs_all hold
  have ex := (linked .insert).2
  have code := (linked .insert).1
  simp only [Code.base, Code.image] at code ex
  have sign := X86.Counts.signed (n := n) (by omega)
  have sign1 := X86.Counts.signed (n := n + 1) (by omega)
  have next : word n + 1#64 = word (n + 1) := X86.Counts.add n 1
  have b1 : DataAccess p.readable src 1 := ⟨by simp [Nat.mod_one], byte⟩
  have n1 : DataAccess p.writable loc 1 := ⟨by simp [Nat.mod_one], new⟩
  rv_steps 2 code ex room [r8, r20, r19, field, sign, sign1, next] 124
  refine ⟨_, .refl, rfl, ?_, _, by simp [readLE], rfl⟩
  exact keepRegs hold (by simp [insertRegs, put_apply])

/-- The epilogue. -/
theorem insertEnd (linked : Linked p m) (room : Room p 67696 800 0 sp)
    (hold : Regs (insertRegs g sp cell obj src loc) r)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 67696) (67696 + 800) cell guard)
    (cells : Cells m sp (insertCells g guard back)) (even : back.toNat % 2 = 0) :
    CheckedArrives p ⟨insertEntry + 124, r, m⟩ fun t => CallSite sp g back t ∧ t.mem = m := by
  obtain ⟨r2, r8, r20, r19, r21, r3, r4, r23, r24, r25, r26, r27⟩ := insertRegs_all hold
  have ex := (linked .insert).2
  have code := (linked .insert).1
  simp only [Code.base, Code.image] at code ex
  have s2 := seen.read
  simp only [Cells, insertCells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] at cells
  obtain ⟨c0, c22, c21, c20, c19, c18, c9, c8, c1⟩ := cells
  rv_walk code ex room [r2, r21, c0, seen.value, c22, c21, c20, c19, c18, c9, c8, c1]
  exact ⟨_, .refl, ⟨even_link even, rfl, by
    simp [CoreSha.saved, put_apply, r3, r4, r23, r24, r25, r26, r27]⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreWitness
