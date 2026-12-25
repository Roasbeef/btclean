import BtcLean.Impl.ISA.X86.ScriptHashCopyCode

/-!
  # The end of VerifyScript on x86-64

  After the copy VerifyScript releases the stack itself. Then it returns.

  Checked claims:
  * Each element with a block is released with its capacity.
  * The function returns its verdict and restores its caller's registers.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp out stop cur a b guard back : Word}
  {r g : Nat → Word} {f : Flags}

/-- One element of the stack is released if it has a block. -/
theorem freeRow (linked : Linked p m) (room : StackRoom p 68560 768 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 752#64) (at_ : r 14 = cur) (read : UserSpan p.readable cur 24)
    (first : readLE m cur 8 = a) (last : readLE m (cur + 16#64) 8 = b) :
    CheckedArrives p ⟨verifyEntry + 768, r, f, m, fs⟩ (fun t =>
      if a = 0 then t.pc = verifyEntry + 798 ∧ t.fsBase = fs ∧
        (∀ j, j ≠ 7 → t.regs j = r j) ∧ t.mem = m
      else Calling sp fs r (storeLE 8 m (sp + 88#64) b) (HeapService.delete).base
        (verifyEntry + 798) t ∧ t.regs 7 = a ∧ t.regs 6 = b - a) := by
  have ex := (linkedPiece linked .free).2
  replace linked := (linkedPiece linked .free).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 768 = Piece.free.base + 123 by decide]
  have r0 : UserSpan p.readable cur 8 := by simpa using read.field 0 8 (by decide)
  have r16 := read.field 16 8 (by decide)
  by_cases null : a = 0#64
  · have test : (a == 0#64) = true := by simpa using null
    x86_steps 1 linked ex room [at_, first, test, ↓reduceIte]
    simp only [null, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun j n7 => by
      simp [put_apply, n7], rfl⟩
  · have test : (a == 0#64) = false := by simpa using null
    x86_steps 1 linked ex room [at_, first, test, Bool.false_eq_true, ↓reduceIte]
    x86_steps 2 linked ex room [top, frame, at_, first, last]
    simp only [null, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl,
      rfl⟩

/-- The next element of the stack. -/
theorem freeNext (linked : Linked p m) (at_ : r 14 = cur) (r3 : r 3 = stop) :
    CheckedArrives p ⟨verifyEntry + 798, r, f, m, fs⟩ (fun t =>
      t.pc = (if cur + 24#64 = stop then verifyEntry + 813 else verifyEntry + 768) ∧
      t.fsBase = fs ∧ t.regs 14 = cur + 24#64 ∧ (∀ j, j ≠ 0 → j ≠ 14 → t.regs j = r j) ∧
      t.mem = m) := by
  have ex := (linkedPiece linked .free).2
  replace linked := (linkedPiece linked .free).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 798 = Piece.free.base + 153 by decide]
  by_cases same : cur + 24#64 = stop
  · have test : (cur + 24#64 == stop) = true := by simpa using same
    x86_steps 1 linked ex linked [at_, r3, test, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] 168
    simp only [same, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, fun j n0 n14 => by
      simp [put_apply, n0, n14], rfl⟩
  · have test : (cur + 24#64 == stop) = false := by simpa using same
    x86_steps 1 linked ex linked [at_, r3, test, Bool.not_false, ↓reduceIte] 168
    simp only [same, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, fun j n0 n14 => by
      simp [put_apply, n0, n14], rfl⟩

/-- The outer block of the stack is released if there is one. -/
theorem freeOuter (linked : Linked p m) (room : StackRoom p 68560 768 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 752#64) (r13 : r 13 = out) (size : readLE m (sp + 128#64) 8 = b) :
    CheckedArrives p ⟨verifyEntry + 813, r, f, m, fs⟩ (fun t =>
      if out = 0 then t.pc = verifyEntry + 836 ∧ t.fsBase = fs ∧
        (∀ j, t.regs j = r j) ∧ t.mem = m
      else Calling sp fs r m (HeapService.delete).base (verifyEntry + 836) t ∧
        t.regs 7 = out ∧ t.regs 6 = b - out) := by
  have ex := (linkedPiece linked .free).2
  replace linked := (linkedPiece linked .free).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 813 = Piece.free.base + 168 by decide]
  by_cases null : out = 0#64
  · have test : (out == 0#64) = true := by simpa using null
    x86_steps 1 linked ex room [r13, test, ↓reduceIte]
    simp only [null, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ => rfl, rfl⟩
  · have test : (out == 0#64) = false := by simpa using null
    x86_steps 1 linked ex room [r13, test, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [top, frame, r13, size]
    simp only [null, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl,
      rfl⟩

/-- The epilogue checks the guard and restores the caller's registers. -/
theorem verifyFrame (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64)
    (tls : UserSpan p.readable (fs + 40#64) 8) (canary : readLE m (fs + 40#64) 8 = guard)
    (saved : readLE m (sp + 696#64) 8 = guard) (s3 : readLE m (sp + 712#64) 8 = g 3)
    (s12 : readLE m (sp + 720#64) 8 = g 12) (s13 : readLE m (sp + 728#64) 8 = g 13)
    (s14 : readLE m (sp + 736#64) 8 = g 14) (s15 : readLE m (sp + 744#64) 8 = g 15)
    (s5 : readLE m (sp + 752#64) 8 = g 5) (link : readLE m (sp + 760#64) 8 = back)
    (user : back.toNat < 2 ^ 47) :
    CheckedArrives p ⟨verifyEntry + 836, r, f, m, fs⟩ (fun t => t.pc = back ∧
      t.regs 4 = sp + 768#64 ∧ (∀ j ∈ calleeSaved, t.regs j = g j) ∧ t.fsBase = fs ∧
      t.mem = m ∧ t.regs 0 = ((r 12).truncate 32).zeroExtend 64) := by
  have ex := (linkedPiece linked .free).2
  replace linked := (linkedPiece linked .free).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 836 = Piece.free.base + 191 by decide]
  x86_steps 1 linked ex room [frame, saved, canary, BitVec.sub_self, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  simp only [frame, BitVec.ofNat_eq_ofNat, BitVec.reduceNeg, BitVec.reduceAdd, BitVec.zero_add,
    BitVec.add_assoc, s3, s12, s13, s14, s15, s5, link, calleeSaved_all]
  refine ⟨room.load _ 8 (by decide), room.load _ 8 (by decide), room.load _ 8 (by decide),
    room.load _ 8 (by decide), room.load _ 8 (by decide), room.load _ 8 (by decide),
    room.load _ 8 (by decide), user, trivial, trivial, ?_⟩
  simp

end BtcLean.Impl.ISA.X86.ScriptHash
