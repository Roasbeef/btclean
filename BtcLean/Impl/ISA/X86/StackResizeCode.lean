import BtcLean.Impl.ISA.X86.InterpreterMultiCounts
import BtcLean.Impl.ISA.X86.PieceTactic
import BtcLean.Impl.ISA.X86.WitnessCode

/-!
  # The code that resizes the script stack on x86-64

  VerifyScript keeps one element of the stack after a witness program. The
  stack has two elements at that point, so that exactly one is removed.

  Checked claims:
  * The code finds the last element and passes its block to operator delete,
    if it has one.
  * The new end of the stack is stored.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter.Multi (headerOffset quotient)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec out last ptr guard back : Word}
  {n cap : Nat} {r g : Nat → Word} {f : Flags}

/-- The entry of the function. -/
abbrev resizeEntry : Word := coreAMD64StackResizeBase

/-- What the prologue has saved. -/
def resizeSaved (guard back : Word) (g : Nat → Word) : List (Word × Nat × Word) :=
  [(24#64, 8, guard), (40#64, 8, g 3), (48#64, 8, g 5), (56#64, 8, g 12), (64#64, 8, g 13),
    (72#64, 8, g 14), (80#64, 8, g 15), (88#64, 8, back)]

/-- The prologue and the search for the last element. -/
theorem resizeEnter (linked : Linked p m) (room : StackRoom p 4104 96 0 sp)
    (top : r 4 = sp + 88#64) (obj : r 7 = vec) (count : r 6 = word n) (small : n < 2 ^ 31)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 4104) (4104 + 96) (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 88#64) 8 = back)
    (read : UserSpan p.readable vec 16)
    (apart : DisjointRead (sp - BitVec.ofNat 64 4104) (4104 + 96) vec 16)
    (first : readLE m vec 8 = out)
    (stop : readLE m (vec + 8#64) 8 = out + word (24 * (n + 1))) :
    CheckedArrives p ⟨resizeEntry, r, f, m, fs⟩ (fun t => t.pc = resizeEntry + 144 ∧
      t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = out + word (24 * n) ∧ t.regs 12 = vec ∧
      t.regs 13 = out + word (24 * n) ∧ t.regs 3 = out + word (24 * n) + 24#64 ∧
      Changes (spots sp [(0#64, 88)]) m t.mem ∧ Cells t.mem sp (resizeSaved guard back r)) := by
  have ex := (linked .resize).2
  replace linked := (linked .resize).1
  simp only [Code.base, Code.image] at linked ex
  have r0 : UserSpan p.readable vec 8 := read.head 8 (by decide)
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have a0 : DisjointRead (sp - BitVec.ofNat 64 4104) (4104 + 96) vec 8 := by
    simpa using apart.field 0 8 (by decide)
  have a8 : DisjointRead (sp - BitVec.ofNat 64 4104) (4104 + 96) (vec + 8#64) 8 :=
    apart.field 8 8 (by decide)
  x86_steps 8 linked ex room [top, obj, count, StackReads.foreign away, StackReads.foreign a0,
    StackReads.foreign a8, canary, first, stop, Counts.distance]
  rw [quotient (n := n + 1) (by omega)]
  have more : decide ((word (n + 1)).toNat < (word n).toNat) = false := by
    rw [Counts.value (by omega), Counts.value (by omega)]
    exact decide_eq_false (by omega)
  have less : decide ((word n).toNat < (word (n + 1)).toNat) = true := by
    rw [Counts.value (by omega), Counts.value (by omega)]
    exact decide_eq_true (by omega)
  have other : (out + word (24 * n) == out + word (24 * (n + 1))) = false := by
    rw [beq_eq_false_iff_ne]
    intro eq
    have := congrArg BitVec.toNat (add_left_cancel eq)
    rw [Counts.value (by omega), Counts.value (by omega)] at this
    omega
  simp only [more, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex room [count, less, ↓reduceIte]
  x86_steps 1 linked ex room [count, headerOffset, other, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex room [] 144
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl, rfl, rfl, ?_,
    by dsimp only; spot_changes, ?_⟩
  · rw [show word (24 * n) + 24#64 = word (24 * (n + 1)) from Counts.add _ 24]
    rfl
  simp only [Cells, resizeSaved, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  stack_reads
  simp only [link, and_self]

/-- The block of the last element goes to operator delete. -/
theorem resizeTest (linked : Linked p m) (room : StackRoom p 4104 96 0 sp) (top : r 4 = sp)
    (r5 : r 5 = last) (read : UserSpan p.readable last 24) (first : readLE m last 8 = ptr)
    (stop : readLE m (last + 16#64) 8 = ptr + word cap) (null : cap = 0 ↔ ptr = 0) :
    CheckedArrives p ⟨resizeEntry + 144, r, f, m, fs⟩ (fun t =>
      if cap = 0 then t.pc = resizeEntry + 165 ∧ t.fsBase = fs ∧
        (∀ j ∈ [3, 4, 5, 12, 13], t.regs j = r j) ∧ t.mem = m
      else Calling sp fs r m (HeapService.delete).base (resizeEntry + 165) t ∧ t.regs 7 = ptr ∧
        t.regs 6 = word cap) := by
  have ex := (linked .resize).2
  replace linked := (linked .resize).1
  simp only [Code.base, Code.image] at linked ex
  have low : UserSpan p.readable last 8 := read.head 8 (by decide)
  have high : UserSpan p.readable (last + 16#64) 8 := read.field 16 8 (by decide)
  by_cases none : cap = 0
  · have test : (ptr == 0#64) = true := by simpa using null.mp none
    simp only [none, ↓reduceIte]
    x86_steps 1 linked ex room [r5, first, test, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, by simp [put_apply], rfl⟩
  · have test : (ptr == 0#64) = false := by simpa using fun eq => none (null.mpr eq)
    simp only [none, ↓reduceIte]
    x86_steps 1 linked ex room [r5, first, test, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [top, r5, stop, Counts.distance]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq], by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩,
      rfl, rfl⟩

/-- The last element was the only one to remove. The new end is stored. -/
theorem resizeStore (linked : Linked p m) (r5 : r 5 = last) (r3 : r 3 = last + 24#64)
    (r12 : r 12 = vec) (r13 : r 13 = last) (own : UserSpan p.writable (vec + 8#64) 8) :
    CheckedArrives p ⟨resizeEntry + 165, r, f, m, fs⟩ (fun t => t.pc = resizeEntry + 84 ∧
      t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.mem = storeLE 8 m (vec + 8#64) last) := by
  have ex := (linked .resize).2
  replace linked := (linked .resize).1
  simp only [Code.base, Code.image] at linked ex
  x86_steps 1 linked ex linked [r5, r3, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  x86_block linked
  x86_norm [r12, r13]
  refine ⟨own, (store_next linked ex own fun linked => ?_).2⟩
  x86_steps 1 linked ex linked [] 84
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

/-- The epilogue. -/
theorem resizeLeave (linked : Linked p m) (room : StackRoom p 4104 96 0 sp) (top : r 4 = sp)
    (tls : UserSpan p.readable (fs + 40#64) 8) (canary : readLE m (fs + 40#64) 8 = guard)
    (cells : Cells m sp (resizeSaved guard back g)) (user : back.toNat < 2 ^ 47) :
    CheckedArrives p ⟨resizeEntry + 84, r, f, m, fs⟩ (fun t => t.pc = back ∧ t.fsBase = fs ∧
      t.regs 4 = sp + 96#64 ∧ (∀ j ∈ calleeSaved, t.regs j = g j) ∧ t.mem = m) := by
  have ex := (linked .resize).2
  replace linked := (linked .resize).1
  simp only [Code.base, Code.image] at linked ex
  simp only [Cells, resizeSaved, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] at cells
  obtain ⟨c0, c3, c5, c12, c13, c14, c15, link⟩ := cells
  x86_steps 1 linked ex room [top, c0, canary, BitVec.sub_self, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  simp only [top, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, c3, c5, c12, c13, c14, c15, link,
    calleeSaved_all]
  refine ⟨room.load _ 8 (by decide), room.load _ 8 (by decide), room.load _ 8 (by decide),
    room.load _ 8 (by decide), room.load _ 8 (by decide), room.load _ 8 (by decide),
    room.load _ 8 (by decide), user, trivial, trivial, ?_⟩
  simp

end BtcLean.Impl.ISA.X86.Witness
