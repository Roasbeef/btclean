import BtcLean.Impl.ISA.X86.InterpreterInner
import BtcLean.Impl.ISA.X86.InterpreterNumeric
import BtcLean.Impl.ISA.X86.Slots

/-!
  # Moving a byte vector onto the script stack on x86-64

  Most handlers build a result in their frame and then call the function
  that moves it onto the stack. If the outer block has room for one more
  header, the function copies three pointers and clears the source.

  Checked claims:
  * The prologue saves the registers and compares the end of the headers with
    the end of the outer block.
  * The move changes only the new header, the end of the stack and the
    source, which is empty afterwards.
  * The epilogue restores the registers and returns.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec place stop src a b c back guard : Word}
  {r g : Nat → Word} {f : Flags}

/-- The function is mapped and executable. -/
def MoveLinked (p : Permissions) (m : Memory) : Prop :=
  Mapped coreAMD64StackMoveBase coreAMD64StackMove m ∧
    UserSpan p.executable coreAMD64StackMoveBase coreAMD64StackMove.size

/-- The stack slots of the function. -/
def moveSlots : List (Word × Nat) :=
  [(18446744073709551544#64, 8), (18446744073709551560#64, 48)]

/-- The saved words of the caller. -/
def moveSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(18446744073709551544#64, guard), (18446744073709551560#64, g 3),
    (18446744073709551568#64, g 5), (18446744073709551576#64, g 12),
    (18446744073709551584#64, g 13), (18446744073709551592#64, g 14),
    (18446744073709551600#64, g 15), (18446744073709551608#64, back)]

/-- The prologue. -/
theorem moveEnter (linked : MoveLinked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp + 18446744073709551608#64)
    (link : readLE m (sp + 18446744073709551608#64) 8 = back)
    (guardAt : readLE m (fs + 40#64) 8 = guard) (readGuard : UserSpan p.readable (fs + 40#64) 8)
    (awayGuard : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 (fs + 40#64) 8)
    (at_ : r 7 = vec) (from_ : r 6 = src) (read : UserSpan p.readable vec 24)
    (last : readLE m (vec + 8#64) 8 = place) (cap : readLE m (vec + 16#64) 8 = stop)
    (awayVec : Apart (sp - BitVec.ofNat 64 65760, 67616) (vec, 24)) :
    CheckedArrives p ⟨coreAMD64StackMoveBase, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64StackMoveBase + (if place = stop then 128 else 49) ∧ t.fsBase = fs ∧
      t.regs 4 = sp + 18446744073709551520#64 ∧ t.regs 3 = place ∧ t.regs 5 = src ∧
      t.regs 6 = stop ∧ t.regs 7 = vec ∧ t.regs 12 = vec ∧
      Changes (spots sp moveSlots) m t.mem ∧ Slots t.mem sp (moveSaved r guard back)) := by
  obtain ⟨linked, ex⟩ := linked
  rw [show coreAMD64StackMoveBase = coreAMD64StackMoveBase + 0 by decide]
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r16 : UserSpan p.readable (vec + 16#64) 8 := read.field 16 8 (by decide)
  have low : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 24 := awayVec.reads
  have v8 := low.field 8 8 (by decide)
  have v16 := low.field 16 8 (by decide)
  by_cases same : place = stop
  · have equal : (place == stop) = true := by simpa using same
    rw [ite_eq_left same]
    x86_steps 8 linked ex room [top, at_, from_, guardAt, last, cap, equal, link,
      StackReads.foreign awayGuard, StackReads.foreign v8, StackReads.foreign v16,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte] 128
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, at_, rfl,
      by spot_changes, ?_⟩
    simp only [Slots, moveSaved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩ <;> x86_norm [link]
  · have differ : (place == stop) = false := by simpa using same
    rw [ite_eq_right same]
    x86_steps 8 linked ex room [top, at_, from_, guardAt, last, cap, differ, link,
      StackReads.foreign awayGuard, StackReads.foreign v8, StackReads.foreign v16,
      Bool.false_eq_true, ↓reduceIte] 49
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, at_, rfl,
      by spot_changes, ?_⟩
    simp only [Slots, moveSaved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩ <;> x86_norm [link]

/-- The epilogue. -/
theorem moveLeave (linked : MoveLinked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp + 18446744073709551520#64) (user : back.toNat < 2 ^ 47)
    (guardAt : readLE m (fs + 40#64) 8 = guard) (readGuard : UserSpan p.readable (fs + 40#64) 8)
    (saved : Slots m sp (moveSaved g guard back)) :
    CheckedArrives p ⟨coreAMD64StackMoveBase + 90, r, f, m, fs⟩ (fun t => t.pc = back ∧
      t.regs 4 = sp ∧ (∀ j ∈ calleeSaved, t.regs j = g j) ∧ t.fsBase = fs ∧ t.mem = m) := by
  obtain ⟨linked, ex⟩ := linked
  simp only [Slots, moveSaved, List.forall_mem_cons] at saved
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, -⟩ := saved
  x86_steps 1 linked ex room [top, s0, guardAt, BitVec.sub_self, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  simp only [top, BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, BitVec.add_zero, s1,
    s2, s3, s4, s5, s6, s7, calleeSaved_all]
  refine ⟨by stack_access room, by stack_access room, by stack_access room, by stack_access room,
    by stack_access room, by stack_access room, by stack_access room, user, trivial, trivial, ?_⟩
  simp

/-- One more store to a listed object. -/
theorem changes_field {rs : List (Word × Nat)} {heap : Memory} {x v : Word} {n k : Nat}
    (h : Changes rs m heap) (mem : (x, n) ∈ rs) (o : Word) (fit : o.toNat + k ≤ n) :
    Changes rs m (storeLE k heap (x + o) v) :=
  h.trans (.store mem fit (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) _ _)

/-- One more store to its first field. -/
theorem changes_first {rs : List (Word × Nat)} {heap : Memory} {x v : Word} {n k : Nat}
    (h : Changes rs m heap) (mem : (x, n) ∈ rs) (fit : k ≤ n) :
    Changes rs m (storeLE k heap x v) :=
  h.trans (.store (off := 0) mem (by omega) (by simp) _ _)

/-- Reads of one header after a store to another one, with and without
offsets. -/
theorem header_past {x y : Word} (away : Apart (x, 24) (y, 24)) :
    (∀ (o q v : Word) (h : Memory), o.toNat + 8 ≤ 24 → q.toNat + 8 ≤ 24 →
      readLE (storeLE 8 h (x + o) v) (y + q) 8 = readLE h (y + q) 8) ∧
    (∀ (q v : Word) (h : Memory), q.toNat + 8 ≤ 24 →
      readLE (storeLE 8 h x v) (y + q) 8 = readLE h (y + q) 8) ∧
    (∀ (o v : Word) (h : Memory), o.toNat + 8 ≤ 24 →
      readLE (storeLE 8 h (x + o) v) y 8 = readLE h y 8) ∧
    ∀ (v : Word) (h : Memory), readLE (storeLE 8 h x v) y 8 = readLE h y 8 := by
  have all (o q v : Word) (h : Memory) (fit : o.toNat + 8 ≤ 24) (fit' : q.toNat + 8 ≤ 24) :
      readLE (storeLE 8 h (x + o) v) (y + q) 8 = readLE h (y + q) 8 := by
    have gap := (away.reads.storeField o.toNat 8 fit).field q.toNat 8 fit'
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq] at gap
    exact gap.read_store _ _
  refine ⟨all, fun q v h fit => ?_, fun o v h fit => ?_, fun v h => ?_⟩
  · simpa using all 0 q v h (by decide) fit
  · simpa using all o 0 v h fit (by decide)
  · simpa using all 0 0 v h (by decide) (by decide)

/-- The header moves and the source is cleared. -/
theorem moveStore (linked : MoveLinked p m) (_room : StackRoom p 65760 1856 0 sp)
    (at_ : r 3 = place) (from_ : r 5 = src) (vecAt : r 7 = vec)
    (writeVec : UserSpan p.writable vec 24) (write : UserSpan p.writable place 24)
    (source : UserSpan p.readable src 24) (clear : UserSpan p.writable src 24)
    (apart : Apart (place, 24) (vec, 24)) (apartS : Apart (place, 24) (src, 24))
    (apartV : Apart (src, 24) (vec, 24)) (first : readLE m src 8 = a)
    (last : readLE m (src + 8#64) 8 = b) (stop : readLE m (src + 16#64) 8 = c) :
    CheckedArrives p ⟨coreAMD64StackMoveBase + 49, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64StackMoveBase + 90 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧
      Changes [(place, 24), (vec + 8#64, 8), (src, 24)] m t.mem ∧
      readLE t.mem place 8 = a ∧ readLE t.mem (place + 8#64) 8 = b ∧
      readLE t.mem (place + 16#64) 8 = c ∧ readLE t.mem (vec + 8#64) 8 = place + 24#64 ∧
      readLE t.mem src 8 = 0) := by
  obtain ⟨linked, ex⟩ := linked
  have v8 : UserSpan p.writable (vec + 8#64) 8 := writeVec.field 8 8 (by decide)
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  have s16 : UserSpan p.readable (src + 16#64) 8 := source.field 16 8 (by decide)
  have s0 : UserSpan p.readable src 16 := by simpa using source.field 0 16 (by decide)
  have c16 : UserSpan p.writable (src + 16#64) 8 := clear.field 16 8 (by decide)
  have c0 : UserSpan p.writable src 16 := by simpa using clear.field 0 16 (by decide)
  x86_steps 5 linked ex _room [at_, from_, vecAt, first, last, stop, beq_self_eq_true,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] 90
  have fromV := header_past apart.symm
  have fromS := header_past apartS.symm
  have over := header_past apartV.symm
  refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, by simp [put_apply], ?_, ?_, ?_, ?_,
    StackReads.eight _ _ _, ?_⟩
  · have one : (place, 24) ∈ [(place, 24), (vec + 8#64, 8), (src, 24)] := by simp
    have three : (src, 24) ∈ [(place, 24), (vec + 8#64, 8), (src, 24)] := by simp
    have two : (vec + 8#64, 8) ∈ [(place, 24), (vec + 8#64, 8), (src, 24)] := by simp
    exact changes_first (changes_field (changes_first (changes_field (changes_field (changes_first
      (changes_field .refl three 16#64 (by decide)) one (by decide)) one 8#64 (by decide)) one
      16#64 (by decide)) three (by decide)) three 8#64 (by decide)) two (by decide)
  all_goals simp (disch := decide) only [fromV, fromS, over, StackReads.skip,
    StackReads.topSkips, StackReads.eight]

end BtcLean.Impl.ISA.X86.Interpreter
