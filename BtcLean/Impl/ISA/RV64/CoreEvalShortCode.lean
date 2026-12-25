import BtcLean.Impl.ISA.RV64.CoreEvalClassify
import BtcLean.Impl.ISA.RV64.CoreEvalWord

/-!
  # A handler with too few operands on RV64

  DUP and HASH160 need one element on the stack. The comparisons and
  CHECKSIG need two. With fewer elements each of them stores the status 17
  and jumps to the common exit.

  Checked claims:
  * `shortOne`, `shortTwo`: these paths leave the loop with the error.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp err vec out altHi altLo : Word} {r g : Nat → Word}
  {count : Nat}

/-- The four copies of the exit with the status 17. -/
private theorem shortExit (linked : Linked p m) (room : Room p 65776 1744 0 sp) (o : Nat)
    (place : o ∈ [13718, 13916, 14296, 14526]) (same : ∀ j ∈ [2, 3, 4, 19], g j = r j)
    (top : r 2 = sp) (errAt : r 19 = err)
    (first : readLE m (sp + 336#64) 8 = altLo) (last : readLE m (sp + 344#64) 8 = altHi)
    (some : err ≠ 0) (write : DataAccess p.writable err 4) :
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 o, g, m⟩
      (FailedAt r altHi altLo (storeLE 4 m err 17)) := by
  have null : (err == 0#64) = false := by simpa using some
  replace top := (same 2 (by simp)).trans top
  replace errAt := (same 19 (by simp)).trans errAt
  have kept : ∀ j ∈ [2, 3, 4], g j = r j := fun j mem => same j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl | rfl | rfl
  · refine enterPiece .late 994 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 3 code ex room [top, errAt, first, last, null, bne]
    exact ⟨_, .refl, by dsimp only; decide, by simpa [put_apply] using kept, rfl, rfl,
      rfl, rfl⟩
  · refine enterPiece .tail 8 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 3 code ex room [top, errAt, first, last, null, bne]
    exact ⟨_, .refl, by dsimp only; decide, by simpa [put_apply] using kept, rfl, rfl,
      rfl, rfl⟩
  · refine enterPiece .tail 388 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 3 code ex room [top, errAt, first, last, null, bne]
    exact ⟨_, .refl, by dsimp only; decide, by simpa [put_apply] using kept, rfl, rfl,
      rfl, rfl⟩
  · refine enterPiece .tail 618 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 3 code ex room [top, errAt, first, last, null, bne]
    exact ⟨_, .refl, by dsimp only; decide, by simpa [put_apply] using kept, rfl, rfl,
      rfl, rfl⟩

/-- DUP and HASH160 need one element. -/
theorem shortOne (linked : Linked p m) (room : Room p 65776 1744 0 sp) (o : Nat)
    (place : o ∈ [1630, 4600]) (top : r 2 = sp) (vecAt : r 9 = vec) (errAt : r 19 = err)
    (read : Span p.readable vec 24) (even : vec.toNat % 8 = 0)
    (start : readLE m vec 8 = out) (stop : readLE m (vec + 8#64) 8 = out)
    (first : readLE m (sp + 336#64) 8 = altLo) (last : readLE m (sp + 344#64) 8 = altHi)
    (some : err ≠ 0) (write : DataAccess p.writable err 4) :
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 o, r, m⟩
      (FailedAt r altHi altLo (storeLE 4 m err 17)) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl
  · refine enterPiece .hash 0 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 2 code ex room [top, vecAt, start, stop, bne, beq_self_eq_true]
    rw [show Piece.hash.base + 12896#64 = evalEntry + BitVec.ofNat 64 14526 by decide]
    exact shortExit linked room 14526 (by simp) (by simp [put_apply]) top errAt first last some
      write
  · refine enterPiece .dup 0 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 2 code ex room [top, vecAt, start, stop, bne, beq_self_eq_true]
    rw [show Piece.dup.base + 9696#64 = evalEntry + BitVec.ofNat 64 14296 by decide]
    exact shortExit linked room 14296 (by simp) (by simp [put_apply]) top errAt first last some
      write

/-- The unsigned test of the size of a short stack. -/
private theorem few_bytes (few : count ≤ 1) : ¬24 < (word (24 * count)).toNat := by
  rw [X86.Counts.value (by omega)]
  omega

/-- The comparisons and CHECKSIG need two elements. -/
theorem shortTwo (linked : Linked p m) (room : Room p 65776 1744 0 sp) (o : Nat)
    (place : o ∈ [1994, 2240]) (top : r 2 = sp) (vecAt : r 9 = vec) (errAt : r 19 = err)
    (read : Span p.readable vec 24) (even : vec.toNat % 8 = 0)
    (start : readLE m vec 8 = out) (stop : readLE m (vec + 8#64) 8 = out + word (24 * count))
    (few : count ≤ 1) (ratioRead : DataAccess p.readable thirdAt 8)
    (first : readLE m (sp + 336#64) 8 = altLo) (last : readLE m (sp + 344#64) 8 = altHi)
    (some : err ≠ 0) (write : DataAccess p.writable err 4) :
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 o, r, m⟩
      (FailedAt r altHi altLo (storeLE 4 m err 17)) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have at_ : Piece.hash.base + 2797082#64 = thirdAt := by decide
  have test := few_bytes few
  simp only [List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl
  · refine enterPiece .hash 364 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 2 code ex room [top, vecAt, start, stop, X86.Counts.distance, at_, test]
    rw [show Piece.hash.base + 12088#64 = evalEntry + BitVec.ofNat 64 13718 by decide]
    exact shortExit linked room 13718 (by simp) (by simp [put_apply]) top errAt first last some
      write
  · refine enterPiece .hash 610 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 2 code ex room [top, vecAt, start, stop, X86.Counts.distance, at_, test]
    rw [show Piece.hash.base + 12286#64 = evalEntry + BitVec.ofNat 64 13916 by decide]
    exact shortExit linked room 13916 (by simp) (by simp [put_apply]) top errAt first last some
      write

end BtcLean.Impl.ISA.RV64.CoreEval
