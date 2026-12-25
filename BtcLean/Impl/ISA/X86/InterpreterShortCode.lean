import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.InterpreterDupCode

/-!
  # Opcodes on a short stack on x86-64

  Each handler first compares the size of the stack with the number of its
  operands. A short stack leads to the common exit with status 17.

  Checked claims:
  * DUP and HASH160 fail on an empty stack.
  * EQUAL, EQUALVERIFY and CHECKSIG fail on fewer than two elements.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec out err altHi altLo : Word} {r : Nat → Word}
  {f : Flags} {n count : Nat}

/-- The status word is written, and the result is zero. -/
private theorem shortExit (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (o : Nat) (place : o ∈ [10111, 10860, 11173, 11354]) (top : r 4 = sp)
    (frame : r 5 = sp + 1840#64) (errAt : readLE m (sp + 152#64) 8 = err)
    (first : readLE m (sp + 320#64) 8 = altLo) (last : readLE m (sp + 328#64) 8 = altHi)
    (some : err ≠ 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 o, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 17)) := by
  have null : (err == 0#64) = false := by simpa using some
  simp only [List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl | rfl | rfl
  · refine enterPiece .mid 448 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    x86_steps 3 code ex room [top, frame, errAt, first, last, null, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
      rfl, rfl⟩
  · refine enterPiece .short 0 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    x86_steps 3 code ex room [top, frame, errAt, first, last, null, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
      rfl, rfl⟩
  · refine enterPiece .short 313 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    x86_steps 3 code ex room [top, frame, errAt, first, last, null, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
      rfl, rfl⟩
  · refine enterPiece .short 494 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    x86_steps 3 code ex room [top, frame, errAt, first, last, null, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
      rfl, rfl⟩

/-- The same exit after stores to scratch slots. -/
private theorem shortLeave {m0 : Memory} (linked : Linked p m)
    (room : StackRoom p 65760 1856 0 sp) (o : Nat) (place : o ∈ [10111, 10860, 11173, 11354])
    (built : Changes (StackBlock.spots sp [(56#64, 8)]) m0 m) (top : r 4 = sp)
    (frame : r 5 = sp + 1840#64) (errAt : readLE m (sp + 152#64) 8 = err)
    (first : readLE m (sp + 320#64) 8 = altLo) (last : readLE m (sp + 328#64) 8 = altHi)
    (some : err ≠ 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 o, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (StackBlock.spots sp [(56#64, 8)]) m0 heap ∧
      FailedAt fs sp (r 12) altHi altLo (storeLE 4 heap err 17) t) := by
  obtain ⟨pc, t, path, done⟩ := shortExit (f := f) (fs := fs) linked room o place top frame errAt
    first last some write
  exact ⟨pc, t, path, m, built, done⟩

/-- DUP and HASH160 need one element. -/
theorem shortOne (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (o : Nat) (place : o ∈ [2564, 6656]) (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = out)
    (errAt : readLE m (sp + 152#64) 8 = err)
    (alt : readLE m (sp + 320#64) 8 = altLo) (altEnd : readLE m (sp + 328#64) 8 = altHi)
    (some : err ≠ 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 o, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 17)) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl
  · refine enterPiece .hash 0 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    x86_steps 1 code ex room [top, frame, vecAt, first, last, beq_self_eq_true, ↓reduceIte]
    exact shortExit linked room 11173 (by simp) (by simp [put_apply, top])
      (by simp [put_apply, frame]) errAt alt altEnd some write
  · refine enterPiece .dup 0 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    x86_steps 1 code ex room [top, frame, vecAt, first, last, beq_self_eq_true, ↓reduceIte]
    exact shortExit linked room 10111 (by simp) (by simp [put_apply, top])
      (by simp [put_apply, frame]) errAt alt altEnd some write

/-- The unsigned test of the size of a short stack. -/
private theorem few_bytes (few : count ≤ 1) :
    (decide ((word (24 * count)).toNat < (24#64).toNat) || word (24 * count) == 24#64) = true := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp few with rfl | rfl <;> decide

/-- The comparisons and CHECKSIG need two elements. -/
theorem shortTwo (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (o : Nat) (place : o ∈ [3342, 3420]) (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = out + word (24 * count))
    (few : count ≤ 1) (errAt : readLE m (sp + 152#64) 8 = err)
    (alt : readLE m (sp + 320#64) 8 = altLo) (altEnd : readLE m (sp + 328#64) 8 = altHi)
    (some : err ≠ 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 o, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (StackBlock.spots sp [(56#64, 8)]) m heap ∧
      FailedAt fs sp (r 12) altHi altLo (storeLE 4 heap err 17) t) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have test := few_bytes few
  simp only [List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl
  · refine enterPiece .equal 0 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    x86_steps 1 code ex room [top, frame, vecAt, first, last, Counts.span, Counts.distance, test,
      ↓reduceIte]
    rw [show Piece.equal.base + 7518#64 = evalEntry + BitVec.ofNat 64 10860 by decide]
    exact shortLeave linked room 10860 (by simp) .refl top frame errAt alt altEnd some write
  · refine enterPiece .equal 78 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    x86_steps 2 code ex room [top, frame, vecAt, first, last, Counts.span, Counts.distance, test,
      ↓reduceIte]
    have built : Changes (StackBlock.spots sp [(56#64, 8)]) m
        (storeLE 8 m (sp + 56#64) (out + word (24 * count))) := by spot_changes
    have now := linked.changes built
      (List.forall_mem_singleton.mpr (room.store 56#64 8 (by decide)))
    rw [show Piece.equal.base + 8012#64 = evalEntry + BitVec.ofNat 64 11354 by decide]
    exact shortLeave now room 11354 (by simp) built top frame (by x86_norm [errAt])
      (by x86_norm [alt]) (by x86_norm [altEnd]) some write

end BtcLean.Impl.ISA.X86.Interpreter
