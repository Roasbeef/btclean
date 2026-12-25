import BtcLean.Impl.ISA.X86.CallingSlot
import BtcLean.Impl.ISA.X86.InterpreterHashCode
import BtcLean.Impl.ISA.X86.Slots
import BtcLean.Impl.ISA.X86.ThrowCode
import BtcLean.Impl.ISA.X86.ThrowService
import BtcLean.Impl.ISA.X86.WalkTactic

/-!
  # A std::string from a C string on x86-64

  The constructor of `CScriptNum` keeps the text of its error in a
  `std::string` at the lowest place of its frame. A string has a pointer,
  a length and 16 bytes that hold either a short text or the capacity.

  Checked claims:
  * The constructor of the string calls strlen, operator new and memcpy with
    the right arguments. It writes only the string, the last byte of the new
    block and its own stack.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs q src back guard buf : Word} {r g : Nat → Word}
  {f : Flags} {n : Nat}

/-- The stack that the constructor of `CScriptNum` may use for its calls. -/
abbrev ThrowRoom (p : Permissions) (q : Word) : Prop := StackRoom p 16392 80 0 q

/-- The saved words of the caller. -/
def textSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(18446744073709551560#64, guard), (18446744073709551576#64, g 3),
    (18446744073709551584#64, g 5), (18446744073709551592#64, g 12),
    (18446744073709551600#64, g 13), (18446744073709551608#64, back)]

/-- The prologue calls strlen. -/
theorem textEnter (code : ThrowLinked p m) (room : ThrowRoom p q)
    (top : r 4 = q + 18446744073709551608#64)
    (link : readLE m (q + 18446744073709551608#64) 8 = back)
    (guardAt : readLE m (fs + 40#64) 8 = guard) (readGuard : UserSpan p.readable (fs + 40#64) 8)
    (awayGuard : DisjointRead (q - BitVec.ofNat 64 16392) 16472 (fs + 40#64) 8)
    (at_ : r 7 = q) (from_ : r 6 = src) (some : src ≠ 0) :
    CheckedArrives p ⟨coreAMD64StringNewBase, r, f, m, fs⟩ (fun t =>
      (∃ heap, Calling (q + 18446744073709551552#64) fs t.regs heap ThrowService.length.base
        (coreAMD64StringNewBase + 56) t) ∧ t.regs 7 = src ∧
      Changes (spots q [(18446744073709551544#64, 64), (0, 8)]) m t.mem ∧
      Slots t.mem q (textSaved r guard back) ∧ t.regs 5 = q ∧ t.regs 12 = src ∧
      t.regs 13 = q + 16#64 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have linked := (code .text).1
  have ex := (code .text).2
  simp only [ThrowCode.base, ThrowCode.image] at linked ex
  rw [show coreAMD64StringNewBase = coreAMD64StringNewBase + 0 by decide]
  have none : (src == 0#64) = false := beq_eq_false_iff_ne.mpr some
  x86_steps 8 linked ex room [top, at_, from_, guardAt, StackReads.foreign awayGuard, none,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, ⟨_, .at_slot (by decide) (by
    dsimp only [ThrowService.base]; decide) rfl rfl rfl⟩, rfl, by spot_changes, ?_, rfl, rfl, rfl,
    by simp [put_apply], by simp [put_apply]⟩
  · simp only [Slots, textSaved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩ <;> x86_norm [link]

/-- A text of at least 16 bytes needs a block. -/
theorem textRequest (code : ThrowLinked p m) (_room : ThrowRoom p q)
    (top : r 4 = q + 18446744073709551552#64) (length : r 0 = 22) :
    CheckedArrives p ⟨coreAMD64StringNewBase + 56, r, f, m, fs⟩ (fun t =>
      (∃ heap, Calling (q + 18446744073709551552#64) fs t.regs heap HeapService.new.base
        (coreAMD64StringNewBase + 145) t) ∧ t.regs 7 = word 23 ∧ t.regs 3 = 22 ∧
      Changes (spots q [(18446744073709551544#64, 8)]) m t.mem ∧
      ∀ j ∈ [5, 12, 13, 14, 15], t.regs j = r j) := by
  have linked := (code .text).1
  have ex := (code .text).2
  simp only [ThrowCode.base, ThrowCode.image] at linked ex
  have large : (!(decide ((22#64 : Word).toNat < (15#64 : Word).toNat) || 22#64 == 15#64)) =
      true := by decide
  x86_steps 2 linked ex _room [top, length, large, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, ⟨_, .at_slot (by decide) (by
    dsimp only [HeapService.base]; decide) rfl rfl rfl⟩, rfl, rfl, by spot_changes,
    by simp [put_apply]⟩

/-- The string gets the block and its capacity. The text is copied. -/
theorem textCopy (code : ThrowLinked p m) (_room : ThrowRoom p q)
    (top : r 4 = q + 18446744073709551552#64) (block : r 0 = buf) (length : r 3 = 22)
    (at_ : r 5 = q) (from_ : r 12 = src) :
    CheckedArrives p ⟨coreAMD64StringNewBase + 145, r, f, m, fs⟩ (fun t =>
      (∃ heap, Calling (q + 18446744073709551552#64) fs t.regs heap ThrowService.copy.base
        (coreAMD64StringNewBase + 170) t) ∧ t.regs 7 = buf ∧ t.regs 6 = src ∧
      t.regs 2 = word 22 ∧ Changes (spots q [(18446744073709551544#64, 8), (0, 24)]) m t.mem ∧
      readLE t.mem q 8 = buf ∧ readLE t.mem (q + 16#64) 8 = 22 ∧ t.regs 3 = 22 ∧
      ∀ j ∈ [5, 12, 14, 15], t.regs j = r j) := by
  have linked := (code .text).1
  have ex := (code .text).2
  simp only [ThrowCode.base, ThrowCode.image] at linked ex
  x86_steps 3 linked ex _room [top, length, block, at_, from_]
  refine ⟨by dsimp only; decide, _, .refl, ⟨_, .at_slot (by decide) (by
    dsimp only [ThrowService.base]; decide) rfl rfl rfl⟩, rfl, rfl, rfl, by spot_changes, ?_, ?_,
    length, by simp [put_apply]⟩ <;> x86_norm [block]

/-- The length and the zero byte are stored, and the epilogue restores the
registers. -/
theorem textLeave (code : ThrowLinked p m) (room : ThrowRoom p q)
    (top : r 4 = q + 18446744073709551552#64) (length : r 3 = 22) (at_ : r 5 = q)
    (user : back.toNat < 2 ^ 47) (block : readLE m q 8 = buf)
    (into : UserSpan p.writable (buf + 22#64) 1)
    (guardAt : readLE m (fs + 40#64) 8 = guard) (readGuard : UserSpan p.readable (fs + 40#64) 8)
    (awayGuard : DisjointRead (q - BitVec.ofNat 64 16392) 16472 (fs + 40#64) 8)
    (gap : DisjointRead (buf + 22#64) 1 (q - BitVec.ofNat 64 16392) 16472)
    (far : DisjointRead (buf + 22#64) 1 (fs + 40#64) 8)
    (saved : Slots m q (textSaved g guard back)) (r14 : r 14 = g 14) (r15 : r 15 = g 15) :
    CheckedArrives p ⟨coreAMD64StringNewBase + 170, r, f, m, fs⟩ (fun t => t.pc = back ∧
      t.regs 4 = q ∧ (∀ j ∈ calleeSaved, t.regs j = g j) ∧ t.fsBase = fs ∧
      t.mem = storeLE 1 (storeLE 8 m (q + 8#64) 22) (buf + 22#64) 0) := by
  have linked := (code .text).1
  have ex := (code .text).2
  simp only [ThrowCode.base, ThrowCode.image] at linked ex
  simp only [Slots, textSaved, List.forall_mem_cons] at saved
  obtain ⟨s0, s1, s2, s3, s4, s5, -⟩ := saved
  have own (o : Word) (skip : ∀ i : Fin 8, 8 ≤ (o + BitVec.ofNat 64 i.val - 8#64).toNat)
      (fit : (o + BitVec.ofNat 64 16392).toNat + 8 ≤ 16472) :
      readLE (storeLE 1 (storeLE 8 m (q + 8#64) 22) (buf + 22#64) 0) (q + o) 8 =
        readLE m (q + o) 8 :=
    (StackReads.beyondTop gap o le_rfl fit).trans (StackReads.skip 8#64 o skip)
  replace s0 := (own _ (by decide) (by decide)).trans s0
  replace s1 := (own _ (by decide) (by decide)).trans s1
  replace s2 := (own _ (by decide) (by decide)).trans s2
  replace s3 := (own _ (by decide) (by decide)).trans s3
  replace s4 := (own _ (by decide) (by decide)).trans s4
  replace s5 := (own _ (by decide) (by decide)).trans s5
  replace guardAt := (far.read_store (storeLE 8 m (q + 8#64) 22) 0).trans
    ((StackReads.foreign awayGuard 8#64 (by decide)).trans guardAt)
  x86_steps 3 linked ex room [top, length, at_, block,
    show BitVec.zeroExtend 64 0#8 = 0 by decide] 76 86
  generalize storeLE 1 (storeLE 8 m (q + 8#64) 22) (buf + 22#64) 0 = heap at *
  x86_steps 1 linked ex room [top, guardAt, s0, BitVec.sub_self, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  simp only [top, BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, BitVec.add_zero, s1,
    s2, s3, s4, s5, calleeSaved_all]
  refine ⟨by stack_access room, by stack_access room, by stack_access room, by stack_access room,
    by stack_access room, user, trivial, trivial, ?_⟩
  simp [r14, r15]

end BtcLean.Impl.ISA.X86.Interpreter
