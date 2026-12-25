import BtcLean.Impl.ISA.X86.InterpreterHashCode
import BtcLean.Impl.ISA.X86.RepStosq

/-!
  # The two digests of HASH160 on x86-64

  The handler runs SHA-256 with one context in the frame and RIPEMD-160
  with another.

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

variable {p : Permissions} {m : Memory} {fs sp a b head : Word} {r : Nat → Word}
  {f : Flags} {n : Nat}

/-- The repeated store changes only its range. -/
private theorem repeat_changes (m : Memory) (sp v : Word) :
    Changes (spots sp [(1488#64, 104)]) m (repeatWord m (sp + 1488#64) 13 v) := by
  intro x out
  refine repeatWord_outside ?_
  have miss := outside_iff.mp out (sp + 1488#64, 104) (by simp [spots])
  exact Nat.le_of_not_lt miss

/-- The SHA-256 context is cleared and constructed. -/
theorem digestStart (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (df : (r dfSlot).getLsbD 0 = false) :
    CheckedArrives p ⟨evalEntry + 9523, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (spots sp [(1488#64, 104)]) m heap ∧
      Calling sp fs (put r 3 (sp + 1488#64)) heap Hasher.sha256.construct
        (evalEntry + 9555) t ∧
      t.regs 7 = sp + 1488#64) := by
  have full := linked
  have ex := (linked.piece .digest).2
  replace linked := (linked.piece .digest).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 9523 = Piece.digest.base + 0 by decide]
  x86_steps 1 linked ex room [top, frame,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 13#64) = 13#64 by decide,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 by decide] 14
  have ctx : UserSpan p.writable (sp + 1488#64) 104 := room.store _ _ (by decide)
  x86_block linked 17
  rw [ite_eq_left ⟨df, show (sp + 1488#64).toNat + 8 * (13#64 : Word).toNat ≤ 2 ^ 64 from ctx.1⟩]
  refine ⟨ctx, ?_⟩
  have keep := repeat_changes m sp 0#64
  have now := full.changes keep (List.forall_mem_singleton.mpr ctx)
  refine enterPiece .digest 17 now (by decide) fun code exT => ?_
  simp only [Piece.image] at code exT
  x86_steps 1 code exT room [top, frame]
  exact ⟨by dsimp only; decide, _, .refl, _, keep, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl,
    by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- The contents of the top element go to the context. -/
theorem digestWrite (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (at_ : r 13 = head) (source : UserSpan p.readable head 24)
    (begin_ : readLE m head 8 = a) (end_ : readLE m (head + 8#64) 8 = a + word n) :
    CheckedArrives p ⟨evalEntry + 9555, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m Hasher.sha256.write (evalEntry + 9574) t ∧
      t.regs 7 = r 3 ∧ t.regs 6 = a ∧ t.regs 2 = word n) := by
  have ex := (linked.piece .digest).2
  replace linked := (linked.piece .digest).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 9555 = Piece.digest.base + 32 by decide]
  have s8 : UserSpan p.readable (head + 8#64) 8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  x86_steps 1 linked ex room [top, at_, begin_, end_, Counts.span, Counts.distance]
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl, rfl⟩

/-- The digest goes to a buffer in the frame. -/
theorem digestFinalize (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (first : readLE m (sp + 960#64) 8 = b)
    (last : readLE m (sp + 968#64) 8 = b + 20#64) :
    CheckedArrives p ⟨evalEntry + 9574, r, f, m, fs⟩ (fun t =>
      Calling sp fs (put (put r 13 b) 14 (sp + 1712#64)) m Hasher.sha256.finalize
        (evalEntry + 9616) t ∧ t.regs 7 = r 3 ∧ t.regs 6 = sp + 1712#64) := by
  have ex := (linked.piece .digest).2
  replace linked := (linked.piece .digest).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 9574 = Piece.digest.base + 51 by decide]
  have size : b + (20#64 + -b) = 20#64 := by bv_omega
  x86_steps 2 linked ex room [top, frame, first, last, size, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩

/-- The RIPEMD-160 context is constructed. -/
theorem digestRipemd (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) :
    CheckedArrives p ⟨evalEntry + 9616, r, f, m, fs⟩ (fun t =>
      Calling sp fs (put r 3 (sp + 1280#64)) m (Hasher.short .ripemd160).construct
        (evalEntry + 9631) t ∧ t.regs 7 = sp + 1280#64) := by
  have ex := (linked.piece .digest).2
  replace linked := (linked.piece .digest).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 9616 = Piece.digest.base + 93 by decide]
  x86_steps 1 linked ex room [top, frame]
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- The digest goes to the second context. -/
theorem digestFeed (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp) (top : r 4 = sp) :
    CheckedArrives p ⟨evalEntry + 9631, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m (Hasher.short .ripemd160).write (evalEntry + 9647) t ∧
      t.regs 7 = r 3 ∧ t.regs 6 = r 14 ∧ t.regs 2 = word 32) := by
  have ex := (linked.piece .digest).2
  replace linked := (linked.piece .digest).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 9631 = Piece.digest.base + 108 by decide]
  x86_steps 1 linked ex room [top]
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl, rfl⟩

/-- The final hash goes to the block of the result. -/
theorem digestLast (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp) (top : r 4 = sp) :
    CheckedArrives p ⟨evalEntry + 9647, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m (Hasher.short .ripemd160).finalize (evalEntry + 9658) t ∧
      t.regs 7 = r 0 ∧ t.regs 6 = r 13) := by
  have ex := (linked.piece .digest).2
  replace linked := (linked.piece .digest).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 9647 = Piece.digest.base + 124 by decide]
  x86_steps 1 linked ex room [top]
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩

/-- The handler goes on with the release of the top element. -/
theorem digestDone (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 9658, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 2843 ∧ t.fsBase = fs ∧ t.regs = r ∧ t.mem = m) := by
  have ex := (linked.piece .digest).2
  replace linked := (linked.piece .digest).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 9658 = Piece.digest.base + 135 by decide]
  x86_block linked
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
