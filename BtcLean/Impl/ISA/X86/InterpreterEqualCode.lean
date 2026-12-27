import BtcLean.Impl.ISA.RV64.EvalLimit
import BtcLean.Impl.ISA.X86.CompareLibrary
import BtcLean.Impl.ISA.X86.InterpreterDupCode

/-!
  # The code of EQUAL on x86-64

  EQUAL and EQUALVERIFY share one handler. It compares the lengths and
  then the bytes. It removes both operands before it pushes the answer.

  Checked claims:
  * The machine steps of the comparison and of the two removals.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec out a b head : Word} {r : Nat → Word}
  {f : Flags} {n j count : Nat}

/-- The arithmetic of a stack with two operands. -/
theorem two_operands (at_ : head = out + word (24 * count)) (small : count ≤ 8000510) :
    head + 48#64 = out + word (24 * (count + 2)) ∧
      out + (word (24 * (count + 2)) + 18446744073709551568#64) = head ∧
      out + (word (24 * (count + 2)) + 18446744073709551592#64) = head + 24#64 ∧
      (word (24 * (count + 2))).sshiftRight 3 * 12297829382473034411#64 = word (count + 2) ∧
      (decide ((word (24 * (count + 2))).toNat < (24#64).toNat) ||
        word (24 * (count + 2)) == 24#64) = false ∧
      decide ((word (count + 2) + 18446744073709551614#64).toNat < (word (count + 2)).toNat) =
        true := by
  have spread (i : Nat) : out + word (24 * count) + word i = out + word (24 * count + i) := by
    rw [BitVec.add_assoc]
    exact congrArg (out + ·) (Counts.add _ i)
  have total : head + 48#64 = out + word (24 * (count + 2)) := by
    rw [at_]
    exact spread 48
  refine ⟨total, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← BitVec.add_assoc, ← total]
    bv_omega
  · rw [← BitVec.add_assoc, ← total]
    bv_omega
  · have := RV64.Eval.count out (n := count + 2) (by omega)
    rwa [Counts.span] at this
  · rw [Counts.value (by omega), Counts.upTo (k := 24) (by omega) (by decide)]
    exact decide_eq_false (by omega)
  · have value : (word (count + 2)).toNat = count + 2 := Counts.value (by omega)
    refine decide_eq_true ?_
    rw [BitVec.toNat_add, value]
    simp
    omega

/-- The two operands are found, and their lengths are compared. -/
theorem equalEnter (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (one : r 13 = 1)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = head + 48#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000510)
    (source : UserSpan p.readable head 24) (source' : UserSpan p.readable (head + 24#64) 24)
    (begin_ : readLE m head 8 = a) (end_ : readLE m (head + 8#64) 8 = a + word n)
    (begin' : readLE m (head + 24#64) 8 = b) (end' : readLE m (head + 32#64) 8 = b + word j)
    (short : n ≤ 520) (short' : j ≤ 520) :
    CheckedArrives p ⟨evalEntry + 3342, r, f, m, fs⟩ (fun t =>
      if n = j ∧ n ≠ 0 then
        Calling sp fs (put (put r 3 (head + 48#64)) 14 out) m coreAMD64MemcmpPLTBase
          (evalEntry + 18118) t ∧ t.regs 7 = a ∧ t.regs 6 = b ∧ t.regs 2 = word n
      else t.pc = evalEntry + 17771 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
        t.regs 12 = r 12 ∧ t.regs 3 = head + 48#64 ∧ t.regs 14 = out ∧
        t.regs 13 = (if n = j then 1 else 0) ∧ t.mem = m) := by
  have full := linked
  have ex := (linked.piece .equal).2
  replace linked := (linked.piece .equal).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 3342 = Piece.equal.base + 0 by decide]
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  obtain ⟨total, h48, h24, size, many, carry⟩ := two_operands at_ small
  rw [total] at last ⊢
  have s8 : UserSpan p.readable (head + 8#64) 8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  have t0 : UserSpan p.readable (head + 24#64) 8 := by simpa using source'.field 0 8 (by decide)
  have t8 : UserSpan p.readable (head + 32#64) 8 := by
    have := source'.field 8 8 (by decide)
    rwa [BitVec.add_assoc] at this
  x86_steps 2 linked ex room [top, frame, vecAt, first, last, Counts.span, Counts.distance, size,
    many, carry, Bool.false_eq_true, ↓reduceIte]
  refine enterPiece .compare 0 full (by decide) fun code exT => ?_
  simp only [Piece.image] at code exT
  have same : (word n == word j) = decide (n = j) := Counts.same (by omega) (by omega)
  have h40 : out + (word (24 * (count + 2)) + 18446744073709551576#64) = head + 8#64 := by
    rw [← BitVec.add_assoc, ← total]
    bv_omega
  have h16 : out + (word (24 * (count + 2)) + 18446744073709551600#64) = head + 32#64 := by
    rw [← BitVec.add_assoc, ← total]
    bv_omega
  x86_steps 1 code exT room [top, frame, h48, h24, h40, h16, begin_, end_, begin', end',
    Counts.span, Counts.distance, same]
  by_cases eq : n = j
  · subst eq
    simp only [decide_true, ↓reduceIte, true_and]
    by_cases none : n = 0
    · subst none
      x86_steps 1 code exT room [show word 0 = 0#64 from rfl, beq_self_eq_true, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame,
        rfl, rfl, rfl, one, rfl⟩
    · have some : (word n == 0#64) = false := by
        have := Counts.same (n := n) (k := 0) (by omega) (by decide)
        rw [show word 0 = 0#64 from rfl] at this
        simpa [this] using none
      x86_steps 2 code exT room [top, some, Bool.false_eq_true, ↓reduceIte]
      simp only [ne_eq, none, not_false_eq_true, ↓reduceIte]
      have target : Piece.compare.base + 18446744073701341487#64 = coreAMD64MemcmpPLTBase := by
        decide
      exact ⟨by dsimp only; decide, _, .refl, ⟨target, rfl, by rw [linkSlot_eq]; rfl,
        by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl, rfl⟩
  · simp only [eq, decide_false, Bool.false_eq_true, false_and, ↓reduceIte]
    x86_steps 1 code exT room [top] 42
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
      rfl, rfl, rfl, rfl⟩

/-- The answer of memcmp becomes a byte. -/
theorem equalAnswer (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 18118, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 17771 ∧ t.fsBase = fs ∧ (∀ i, i ≠ 13 → t.regs i = r i) ∧
      (t.regs 13).truncate 8 = (if (r 0).truncate 32 = 0#32 then 1#8 else 0#8) ∧ t.mem = m) := by
  have ex := (linked.piece .compare).2
  replace linked := (linked.piece .compare).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 18118 = Piece.compare.base + 389 by decide]
  x86_steps 1 linked ex linked [BitVec.add_zero] 42
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    fun i ne => by simp [put_apply, ne], ?_, rfl⟩
  dsimp only
  generalize r 13 = x
  generalize r 0 = y
  simp only [put_apply, ↓reduceIte]
  by_cases zero : y.truncate 32 = 0#32
  · have : (BitVec.zeroExtend 64 (BitVec.truncate 32 y) == 0#64) = true := by bv_decide
    simp only [zero, ↓reduceIte]
    bv_decide
  · have : (BitVec.zeroExtend 64 (BitVec.truncate 32 y) == 0#64) = false := by bv_decide
    simp only [this, zero, Bool.false_eq_true, ↓reduceIte]
    bv_decide

/-- The top operand is removed. The answer byte stays in a register. -/
theorem equalFirst {c : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (writeVec : UserSpan p.writable vec 24) (ended : r 3 = head + 24#64) (start : r 14 = out)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (source : UserSpan p.readable head 24) (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨evalEntry + 17771, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(vec + 8#64, 8)] m heap ∧ readLE heap (vec + 8#64) 8 = head ∧
      if a = 0 then (t.pc = evalEntry + 17823 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
        t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 0 = head ∧
        t.regs 14 = out) ∧ t.mem = heap
      else Calling sp fs (put r 15 vec) heap (HeapService.delete).base (evalEntry + 17816) t ∧
        t.regs 7 = a ∧ t.regs 6 = word c) := by
  have full := linked
  have ex := (linked.piece .compare).2
  replace linked := (linked.piece .compare).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 17771 = Piece.compare.base + 42 by decide]
  have w8 : UserSpan p.writable (vec + 8#64) 8 := writeVec.field 8 8 (by decide)
  have s16 : UserSpan p.readable (head + 16#64) 8 := source.field 16 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  obtain ⟨some, long, -⟩ := end_differs at_ small
  have gap : DisjointRead (vec + 8#64) 8 (head + 16#64) 8 :=
    ((show DisjointRead vec 24 head 24 from apart.reads).storeField 8 8 (by decide)).field 16 8
      (by decide)
  x86_steps 3 linked ex room [top, frame, vecAt, ended, start, some, begin_, Bool.false_eq_true,
    ↓reduceIte]
  have built : Changes [(vec + 8#64, 8)] m (storeLE 8 m (vec + 8#64) head) := storeLE_changes
  have now := full.changes built (List.forall_mem_singleton.mpr w8)
  by_cases none : a = 0#64
  · subst none
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _,
      ⟨by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl, start⟩, rfl⟩
  · have some' : (a == 0#64) = false := by simpa using none
    simp only [some', Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [top, ended, gap.read_store, stop_, Counts.span, Counts.distance]
    refine ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _, ?_⟩
    rw [ite_eq_right (show ¬a = 0#64 from none)]
    exact ⟨⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩

/-- Both ends of the stack are read again after the release. -/
theorem equalBetween (linked : Linked p m) (at_ : r 15 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = head) :
    CheckedArrives p ⟨evalEntry + 17816, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 17823 ∧ t.fsBase = fs ∧ (∀ i, i ≠ 0 → i ≠ 14 → t.regs i = r i) ∧
      t.regs 0 = head ∧ t.regs 14 = out ∧ t.mem = m) := by
  have ex := (linked.piece .compare).2
  replace linked := (linked.piece .compare).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 17816 = Piece.compare.base + 87 by decide]
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  x86_steps 1 linked ex linked [at_, first, last] 94
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    fun i n0 n1 => by simp [put_apply, n0, n1], rfl, rfl, rfl⟩

/-- The second operand is removed. -/
theorem equalSecond {c : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (writeVec : UserSpan p.writable vec 24) (ended : r 0 = head + 24#64) (start : r 14 = out)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (source : UserSpan p.readable head 24) (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨evalEntry + 17823, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(vec + 8#64, 8)] m heap ∧ readLE heap (vec + 8#64) 8 = head ∧
      if a = 0 then (t.pc = evalEntry + 17872 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
        t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 3 = head) ∧ t.mem = heap
      else Calling sp fs (put (put r 14 vec) 3 head) heap (HeapService.delete).base
        (evalEntry + 17868) t ∧ t.regs 7 = a ∧ t.regs 6 = word c) := by
  have full := linked
  have ex := (linked.piece .compare).2
  replace linked := (linked.piece .compare).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 17823 = Piece.compare.base + 94 by decide]
  have w8 : UserSpan p.writable (vec + 8#64) 8 := writeVec.field 8 8 (by decide)
  have s16 : UserSpan p.readable (head + 16#64) 8 := source.field 16 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  obtain ⟨some, long, -⟩ := end_differs at_ small
  have gap : DisjointRead (vec + 8#64) 8 (head + 16#64) 8 :=
    ((show DisjointRead vec 24 head 24 from apart.reads).storeField 8 8 (by decide)).field 16 8
      (by decide)
  x86_steps 3 linked ex room [top, frame, vecAt, ended, start, some, begin_, Bool.false_eq_true,
    ↓reduceIte]
  have built : Changes [(vec + 8#64, 8)] m (storeLE 8 m (vec + 8#64) head) := storeLE_changes
  have now := full.changes built (List.forall_mem_singleton.mpr w8)
  by_cases none : a = 0#64
  · subst none
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _,
      ⟨by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl⟩, rfl⟩
  · have some' : (a == 0#64) = false := by simpa using none
    simp only [some', Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [top, ended, gap.read_store, stop_, Counts.span, Counts.distance]
    refine ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _, ?_⟩
    rw [ite_eq_right (show ¬a = 0#64 from none)]
    exact ⟨⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩

/-- The end of the stack is read again after the release. -/
theorem equalRemoved (linked : Linked p m) (at_ : r 14 = vec) (read : UserSpan p.readable vec 24)
    (last : readLE m (vec + 8#64) 8 = head) :
    CheckedArrives p ⟨evalEntry + 17868, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 17872 ∧ t.fsBase = fs ∧ (∀ i, i ≠ 3 → t.regs i = r i) ∧
      t.regs 3 = head ∧ t.mem = m) := by
  have ex := (linked.piece .compare).2
  replace linked := (linked.piece .compare).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 17868 = Piece.compare.base + 139 by decide]
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  x86_steps 1 linked ex linked [at_, last] 143
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    fun i n0 => by simp [put_apply, n0], rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
