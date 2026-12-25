import BtcLean.Impl.ISA.X86.InterpreterAppendEnter
import BtcLean.Impl.ISA.X86.InterpreterCopySplit

/-!
  # The new element of the push function on x86-64

  The function writes null pointers to the new header, asks for a block for
  the contents and copies them. An empty element needs no block.

  Checked claims:
  * The header has the block and the end of the block when the copy starts.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs vec out item array place ptr a x : Word} {n len : Nat}

/-- The code asks for a block for the contents. -/
theorem appendItem (helpers : StackHelpers p m) (room : StackRoom p 4104 112 0 sp) (top : r 4 = sp)
    (kept : ∀ j ∈ calleeSaved, r j = append out vec item (word (24 * n)) x n j)
    (block : r 0 = array) (at_ : place = array + word (24 * n))
    (write : UserSpan p.writable place 24)
    (low : DisjointRead place 24 (sp - BitVec.ofNat 64 4104) 4216)
    (access : UserSpan p.readable item 16) (gap : DisjointRead place 24 item 16)
    (first : readLE m item 8 = ptr) (last : readLE m (item + 8#64) 8 = ptr + word len)
    (small : len ≤ 520) :
    CheckedArrives p ⟨coreAMD64StackPushBase + 563, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes ((place, 24) :: spots sp [(18446744073709551608#64, 8), (8#64, 8)]) m t.mem ∧
      if len = 0 then t.pc = coreAMD64StackPushBase + 415 ∧ t.regs 4 = sp ∧ t.fsBase = fs ∧
        (∀ j ∈ calleeSaved, t.regs j = append out vec (word len) place array n j) ∧
        t.regs 1 = 0 ∧ readLE t.mem place 8 = 0 ∧ readLE t.mem (place + 16#64) 8 = 0
      else Calling sp fs (append out vec item place array n) heap (HeapService.new).base
          (coreAMD64StackPushBase + 350) t ∧
        t.regs 7 = word len ∧ readLE t.mem (sp + 8#64) 8 = word len) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  have i8 : UserSpan p.readable (item + 8#64) 8 := access.field 8 8 (by decide)
  have i0 : UserSpan p.readable item 8 := by simpa using access.field 0 8 (by decide)
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  have g0 : DisjointRead (place + 16#64) 8 item 8 := by
    simpa using (gap.storeField 16 8 (by decide)).field 0 8 (by decide)
  have g8 : DisjointRead (place + 16#64) 8 (item + 8#64) 8 :=
    (gap.storeField 16 8 (by decide)).field 8 8 (by decide)
  have at0 : word (24 * n) + array = place := by rw [at_, BitVec.add_comm]
  have at16 : word (24 * n) + (array + 16#64) = place + 16#64 := by rw [← BitVec.add_assoc, at0]
  have at8 : word (24 * n) + (array + 8#64) = place + 8#64 := by rw [← BitVec.add_assoc, at0]
  rw [calleeSaved_all] at kept
  obtain ⟨r3, r5, r12, r13, r14, r15⟩ := kept
  simp only [append] at r3 r5 r12 r13 r14 r15
  x86_steps 3 linked ex room [top, block, r12, r13, first, last, at0, at16, at8,
    Counts.span, Counts.distance, sizeZero small]
  have edge : (place, 24) ∈ (place, 24) :: spots sp [((18446744073709551608#64 : Word), 8),
    (8#64, 8)] := List.mem_cons_self
  by_cases none : len = 0
  · subst none
    simp only [↓reduceIte]
    x86_steps 4 linked ex room [top, r12, r13, at0, at16, at8, beq_self_eq_true, ↓reduceIte] 415
    refine ⟨by dsimp only; decide, _, .refl, m, ?_, rfl, by simp [put_apply, top], rfl, ?_,
      by simp [put_apply], ?_, ?_⟩
    · move_changes
    · simp [calleeSaved, put_apply, append, r3, r5, r14]
    · x86_norm [BitVec.add_zero]
    · x86_norm [BitVec.add_zero]
  · simp only [none, ↓reduceIte]
    x86_steps 4 linked ex room [top, r12, r13, at0, at16, at8, none, sizeZero small,
      sizePlus small, spanBack, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, _, ?_, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, ?_, ?_⟩
    · move_changes
    · dsimp only [HeapService.base]; decide
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply, append, r3, r5, r12, r14]
    · change readLE _ (sp + 8#64) 8 = word len
      rw [StackReads.beyond low 8#64 8#64 (by decide) (by decide),
        StackReads.beyondTop low 8#64 (by decide) (by decide), StackReads.eight]
    · rw [StackReads.skip _ _ (by decide), StackReads.beyond low 8#64 8#64 (by decide) (by decide),
        StackReads.beyondTop low 8#64 (by decide) (by decide), StackReads.eight]

end BtcLean.Impl.ISA.X86.Interpreter
