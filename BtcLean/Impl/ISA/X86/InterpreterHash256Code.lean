import BtcLean.Impl.ISA.X86.InterpreterHashCode
import BtcLean.Impl.ISA.X86.InterpreterSlice
import BtcLean.Impl.ISA.X86.RepStosq

/-!
  # The code of HASH256 on x86-64

  The handler runs SHA-256 twice in the same context. The inner digest goes
  to a buffer in the frame.

  Checked claims:
  * The machine steps around the six calls.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

private def twiceRaw := isa_region coreAMD64EvalScript 9737 133
private def twiceCode := twiceRaw.val
private def twicePart : Slice := ⟨9737, twiceCode, _, by decide +kernel, twiceRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp a b head : Word} {r : Nat → Word}
  {f : Flags} {n : Nat}

/-- The repeated store changes only its range. -/
private theorem repeat_changes (m : Memory) (sp v : Word) :
    Changes (spots sp [(1600#64, 104)]) m (repeatWord m (sp + 1600#64) 13 v) := by
  intro x out
  refine repeatWord_outside ?_
  have miss := outside_iff.mp out (sp + 1600#64, 104) (by simp [spots])
  exact Nat.le_of_not_lt miss

/-- The context is cleared and constructed. -/
theorem twiceStart (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (df : (r dfSlot).getLsbD 0 = false) :
    CheckedArrives p ⟨evalEntry + 9737, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (spots sp [(1600#64, 104)]) m heap ∧
      Calling sp fs (put r 3 (sp + 1600#64)) heap Hasher.sha256.construct (evalEntry + 9769) t ∧
      t.regs 7 = sp + 1600#64) := by
  have full := linked
  refine enterSlice twicePart twiceCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 13#64) = 13#64 by decide,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 by decide] 14
  have ctx : UserSpan p.writable (sp + 1600#64) 104 := room.store _ _ (by decide)
  x86_block code 17
  rw [ite_eq_left ⟨df, show (sp + 1600#64).toNat + 8 * (13#64 : Word).toNat ≤ 2 ^ 64 from ctx.1⟩]
  refine ⟨ctx, ?_⟩
  have keep := repeat_changes m sp 0#64
  have now := full.changes keep (List.forall_mem_singleton.mpr ctx)
  refine enterSlice twicePart twiceCode 17 now rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame]
  exact ⟨by dsimp only; decide, _, .refl, _, keep, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl,
    by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- The contents of the top element go to the context. -/
theorem twiceWrite (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (at_ : r 13 = head) (source : UserSpan p.readable head 24)
    (begin_ : readLE m head 8 = a) (end_ : readLE m (head + 8#64) 8 = a + word n) :
    CheckedArrives p ⟨evalEntry + 9769, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m Hasher.sha256.write (evalEntry + 9788) t ∧
      t.regs 7 = r 3 ∧ t.regs 6 = a ∧ t.regs 2 = word n) := by
  have s8 : UserSpan p.readable (head + 8#64) 8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  refine enterSlice twicePart twiceCode 32 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, at_, begin_, end_, Counts.span, Counts.distance]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl, rfl⟩

/-- The inner digest goes to a buffer in the frame. -/
theorem twiceFinalize (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (first : readLE m (sp + 960#64) 8 = b)
    (last : readLE m (sp + 968#64) 8 = b + 32#64) :
    CheckedArrives p ⟨evalEntry + 9788, r, f, m, fs⟩ (fun t =>
      Calling sp fs (put (put r 13 b) 14 (sp + 1744#64)) m Hasher.sha256.finalize
        (evalEntry + 9830) t ∧ t.regs 7 = r 3 ∧ t.regs 6 = sp + 1744#64) := by
  have size : b + (32#64 + -b) = 32#64 := by bv_omega
  refine enterSlice twicePart twiceCode 51 linked rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [top, frame, first, last, size, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩

/-- The context starts again. -/
theorem twiceReset (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp) (top : r 4 = sp) :
    CheckedArrives p ⟨evalEntry + 9830, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m CoreSha.Service.reset.base (evalEntry + 9838) t ∧ t.regs 7 = r 3) := by
  refine enterSlice twicePart twiceCode 93 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- The inner digest goes to the context. -/
theorem twiceFeed (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp) (top : r 4 = sp) :
    CheckedArrives p ⟨evalEntry + 9838, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m Hasher.sha256.write (evalEntry + 9854) t ∧
      t.regs 7 = r 0 ∧ t.regs 6 = r 14 ∧ t.regs 2 = word 32) := by
  refine enterSlice twicePart twiceCode 101 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl, rfl⟩

/-- The outer digest goes to the block of the result. -/
theorem twiceLast (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp) (top : r 4 = sp) :
    CheckedArrives p ⟨evalEntry + 9854, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m Hasher.sha256.finalize (evalEntry + 9865) t ∧
      t.regs 7 = r 0 ∧ t.regs 6 = r 13) := by
  refine enterSlice twicePart twiceCode 117 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩

/-- The handler goes on with the release of the top element. -/
theorem twiceDone (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 9865, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 2843 ∧ t.fsBase = fs ∧ t.regs = r ∧ t.mem = m) := by
  refine enterSlice twicePart twiceCode 128 linked rfl (by decide) fun code ex => ?_
  x86_block code
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
