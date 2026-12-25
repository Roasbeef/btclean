import BtcLean.Impl.ISA.X86.CoreTaprootEnterCode
import BtcLean.Impl.ISA.X86.WitnessProgramLeaveCode

/-!
  # The key path in the code of x86-64 VerifyWitnessProgram

  One witness item is a signature for the output key. The function calls
  the signature check through the virtual table of the checker.

  Checked claims:
  * Without witness items the function sets its status and returns false.
  * One witness item cannot be an annex, and the function calls the
    signature check with the item and the program.
  * After the call the function stores the verdict, and a success clears the
    status.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)
open Witness (Linked programEntry ProgramBad)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp err src obj ptr checker table target sig : Word}
  {r : Nat → Word} {f : Flags} {len n : Nat} {ok : Bool}

/-- An empty witness is an error. -/
theorem noItems (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (status : r 13 = err) (some : err ≠ 0)
    (count : readLE m (sp + 32#64) 8 = 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨programEntry + 1328, r, f, m, fs⟩ (ProgramBad r m fs sp err 38) := by
  have whole := linked
  have ex := (linkedPiece linked .items).2
  replace linked := (linkedPiece linked .items).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1328 = Piece.items.base + 0 by decide]
  have none : (err == 0#64) = false := beq_false_of_ne some
  x86_steps 1 linked ex room [frame, count, beq_self_eq_true, ↓reduceIte]
  refine Witness.Program.enterPiece .script 9 whole (by decide) fun linked ex => ?_
  simp only [Witness.Program.Piece.image] at linked ex
  x86_steps 4 linked ex room [status, none, Bool.false_eq_true, ↓reduceIte, frame]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ _ => rfl, rfl⟩

/-- One item is not an annex. -/
theorem oneItem (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (count : readLE m (sp + 32#64) 8 = 1) (bytes : r 0 = 24) :
    CheckedArrives p ⟨programEntry + 1328, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 1481 ∧ t.fsBase = fs ∧ (∀ j, j ≠ 0 → t.regs j = r j) ∧
      t.mem = storeLE 1 (storeLE 1 m (sp + 569#64) 0) (sp + 568#64) 1) := by
  have whole := linked
  have ex := (linkedPiece linked .items).2
  replace linked := (linkedPiece linked .items).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1328 = Piece.items.base + 0 by decide]
  have some : (1#64 == 0#64) = false := by decide
  have one : (24#64 == 24#64) = true := by decide
  have same : (1#64 == 1#64) = true := by decide
  x86_steps 2 linked ex room [frame, count, bytes, some, one, Bool.false_eq_true, ↓reduceIte]
  refine enterPiece .single 0 whole (by decide) fun linked ex => ?_
  simp only [Piece.image] at linked ex
  x86_steps 1 linked ex room [frame]
  refine enterPiece .items 51 whole (by decide) fun linked ex => ?_
  simp only [Piece.image] at linked ex
  x86_steps 3 linked ex room [frame, count, same, ↓reduceIte] 153
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    fun j zero => by simp [put_apply, zero], rfl⟩

/-- The arguments of the signature check are in place, and R10 holds the
address of the method. -/
theorem keyArguments (linked : Linked p m) (room : StackRoom p 67808 744 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 720#64) (rows : r 14 = src) (user : readLE m (sp + 40#64) 8 = checker)
    (slot : readLE m (sp + 56#64) 8 = obj) (read : UserSpan p.readable obj 16)
    (first : readLE m obj 8 = ptr) (last : readLE m (obj + 8#64) 8 = ptr + word 32)
    (itemRead : UserSpan p.readable src 16) (start : readLE m src 8 = sig)
    (stop : readLE m (src + 8#64) 8 = sig + word len)
    (object : UserSpan p.readable checker 8) (vtable : readLE m checker 8 = table)
    (entryRead : UserSpan p.readable (table + 8#64) 8)
    (method : readLE m (table + 8#64) 8 = target) :
    CheckedArrives p ⟨programEntry + 1481, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 1541 ∧ t.fsBase = fs ∧ t.regs 4 = sp + 18446744073709551600#64 ∧
      (∀ j ∈ calleeSaved, j ≠ 3 → t.regs j = r j) ∧ t.regs 10 = target ∧ t.regs 7 = checker ∧
      t.regs 6 = sig ∧ t.regs 2 = word len ∧ t.regs 1 = ptr ∧ t.regs 8 = 32 ∧ t.regs 9 = 2 ∧
      Changes (spots sp [(18446744073709551600#64, 16)]) m t.mem ∧
      Cells t.mem sp [(18446744073709551600#64, 8, sp + 528#64),
        (18446744073709551608#64, 8, r 13)]) := by
  have ex := (linkedPiece linked .key).2
  replace linked := (linkedPiece linked .key).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1481 = Piece.key.base + 0 by decide]
  have o0 : UserSpan p.readable obj 8 := read.head 8 (by decide)
  have o8 : UserSpan p.readable (obj + 8#64) 8 := read.at_ 8 8 (by decide)
  have i0 : UserSpan p.readable src 8 := itemRead.head 8 (by decide)
  have i8 : UserSpan p.readable (src + 8#64) 8 := itemRead.at_ 8 8 (by decide)
  x86_steps 3 linked ex room [top, frame, rows, user, slot, first, last, start, stop, vtable,
    method, Counts.distance] 60
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, by spot_changes, ?_⟩
  · simp [calleeSaved, put_apply]
  · simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    stack_reads
    exact ⟨trivial, trivial⟩

/-- A one-byte store uses only the low byte of its value. -/
private theorem storeByte {a v w : Word} (same : v.truncate 8 = w.truncate 8) :
    storeLE 1 m a v = storeLE 1 m a w := by
  funext q
  simp only [storeLE]
  split
  · rename_i lt
    rw [show (q - a).toNat = 0 by omega]
    simpa using same
  · rfl

/-- The verdict is stored and the size of the empty script is read back. A
success clears the status. -/
theorem keyResume (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (top : r 4 = sp + 18446744073709551600#64) (frame : r 5 = sp + 720#64) (status : r 13 = err)
    (some : err ≠ 0) (value : (r 0).truncate 8 = if ok then 1#8 else 0#8)
    (size : readLE m (sp + 140#64) 4 = 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨programEntry + 1544, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 300 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 720#64 ∧
      t.regs 0 = 0 ∧ t.mem = if ok then storeLE 4 (storeLE 1 m (sp + 56#64) 1) err 0
        else storeLE 1 m (sp + 56#64) 0) := by
  have ex := (linkedPiece linked .key).2
  replace linked := (linkedPiece linked .key).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1544 = Piece.key.base + 63 by decide]
  have none : (err == 0#64) = false := beq_false_of_ne some
  have low : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (r 0)))))) =
        if ok then 1#64 else 0#64 := by
    have : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (r 0))) =
        (r 0).truncate 8 := by bv_decide
    rw [this, value]
    cases ok <;> decide
  cases ok
  · have zero : (0#64 == 0#64) = true := by decide
    simp only [Bool.false_eq_true, ↓reduceIte] at low value ⊢
    x86_steps 2 linked ex room [top, frame, size, low, zero, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl,
      storeByte value⟩
  · have one : (1#64 == 0#64) = false := by decide
    simp only [↓reduceIte] at low value ⊢
    x86_steps 5 linked ex room [top, frame, size, low, one, status, none, Bool.false_eq_true,
      ↓reduceIte] 109
    refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl, ?_⟩
    exact congrArg (storeLE 4 · err 0#64) (storeByte value)

end BtcLean.Impl.ISA.X86.CoreTaproot
