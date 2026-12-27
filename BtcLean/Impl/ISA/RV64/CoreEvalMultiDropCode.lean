import BtcLean.Impl.ISA.HeapScriptSnoc
import BtcLean.Impl.ISA.RV64.CoreDelete
import BtcLean.Impl.ISA.RV64.CoreEvalAppendCode
import BtcLean.Impl.ISA.RV64.CoreEvalMultiCounts
import BtcLean.Impl.ISA.RV64.CoreEvalMultiPieces
import BtcLean.Impl.ISA.RV64.CorePush

/-!
  # The loop that removes signatures from the script code on RV64

  Before BIP143 the script code loses every push of every signature. The
  loop from +10672 visits the signatures from the top of the stack. X25 is
  the negative distance of the signature from the end of the stack, and X8
  its last value.

  Checked claims:
  * The steps before, between and after the calls of one iteration.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {out last data : Word} {E : EvalCall} {r g : Nat → Word}
  {count d e : Nat} {vals : List (Nat × Word)} {pc : Word} {v : State}

/-- A callee returns with the same values in these registers. -/
theorem _root_.BtcLean.Impl.ISA.RV64.CoreEval.Regs.returned (h : Regs vals g)
    (site : CallSite (g 2) g pc v)
    (own : ∀ v ∈ vals, v.1 ∈ 2 :: saved) : Regs vals v.regs := by
  intro x mem
  refine Eq.trans ?_ (h x mem)
  rcases List.mem_cons.mp (own x mem) with eq | kept
  · rw [eq]
    exact site.top
  · exact site.kept _ kept

/-- The registers after the counts. X8 holds the result so far, X20 the
constant for the length of a vector and X26 the end of the stack. -/
def bodyLive (E : EvalCall) (last : Word) : List (Nat × Word) :=
  E.live ++ [(8, 1), (20, third), (26, last)]

/-- The registers of the loop. The next signature is `e` headers below the
end of the stack, and the last one is before the distance `d`. -/
def dropLive (E : EvalCall) (e d : Nat) : List (Nat × Word) :=
  [(2, E.sp), (3, E.g 3), (4, E.g 4), (8, -word d), (9, E.vec), (18, E.sp + 928#64), (19, E.err),
    (20, third), (21, E.version), (22, E.sp + 896#64), (23, 0), (25, -word e), (26, 28),
    (27, E.stop)]

/-- The loop saves four registers. -/
def dropSpills (E : EvalCall) : List (Word × Nat × Word) :=
  [(144#64, 8, E.version), (152#64, 8, word E.position), (160#64, 8, E.closed),
    (176#64, 8, E.script)]

/-- The registers of the loop one by one. -/
theorem dropLive_all (h : Regs (dropLive E e d) r) : r 2 = E.sp ∧ r 3 = E.g 3 ∧ r 4 = E.g 4 ∧
    r 8 = -word d ∧ r 9 = E.vec ∧ r 18 = E.sp + 928#64 ∧ r 19 = E.err ∧ r 20 = third ∧
    r 21 = E.version ∧ r 22 = E.sp + 896#64 ∧ r 23 = 0 ∧ r 25 = -word e ∧ r 26 = 28 ∧
    r 27 = E.stop := by
  simpa [Regs, dropLive] using h

/-- The registers after the counts one by one. -/
theorem bodyLive_all (h : Regs (bodyLive E last) r) : (r 2 = E.sp ∧ r 3 = E.g 3 ∧ r 4 = E.g 4 ∧
    r 9 = E.vec ∧ r 18 = E.script ∧ r 19 = E.err ∧ r 21 = E.version ∧ r 22 = E.version ∧
    r 23 = word E.position ∧ r 24 = E.closed ∧ r 27 = E.stop) ∧ r 8 = 1 ∧ r 20 = third ∧
    r 26 = last := by
  simpa [Regs, bodyLive, EvalCall.live, List.forall_mem_append, and_assoc]
    using h

/-- The loop runs once for each signature. -/
theorem dropStart {keys sigs : Nat} (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : Regs (bodyLive E (out + word (24 * count))) r) (r14 : r 14 = out) (r13 : r 13 = out)
    (r16 : r 16 = word sigs) (sigsAt : readLE m (E.sp + 128#64) 8 = word sigs)
    (keysAt : readLE m (E.sp + 120#64) 8 = word keys)
    (flagsAt : readLE m (E.sp + 56#64) 8 = E.flags) (policy : 65536#64 &&& E.flags = 0)
    (few : keys ≤ 20) (good : sigs ≤ keys) :
    CheckedArrives p ⟨evalEntry + 10612, r, m⟩ (fun t =>
      if sigs = 0 then t.pc = evalEntry + 14734 ∧ t.mem = m ∧
        Regs (bodyLive E (out + word (24 * count))) t.regs
      else t.pc = evalEntry + 10672 ∧ t.regs 14 = out ∧ t.regs 15 = word (24 * count) ∧
        Regs (dropLive E (keys + 3) (keys + 3 + sigs)) t.regs ∧
        Changes (spots E.sp [(144, 24), (176, 8)]) m t.mem ∧ Cells t.mem E.sp (dropSpills E)) := by
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  obtain ⟨⟨r2, r3, r4, r9, r18, r19, r21, r22, r23, r24, r27⟩, r8, r20, r26⟩ := bodyLive_all hold
  rw [show evalEntry + 10612 = Part.body.base + 224 by decide]
  have none : (word sigs == 0#64) = decide (sigs = 0) := X86.Counts.same (by omega) (by decide)
  rv_steps 1 linked ex room [r2, sigsAt, none, bne]
  by_cases zero : sigs = 0
  · simp only [zero, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex room [r2]
    refine ⟨_, .refl, by dsimp only; decide, rfl, ?_⟩
    simp [Regs, bodyLive, EvalCall.live, put_apply, *]
  simp only [zero, decide_false, Bool.not_false, ↓reduceIte]
  have less := lessOne (n := sigs) (by omega)
  have begin_ : BitVec.signExtend 64 (BitVec.truncate 32 (18446744073709551613#64 + -word keys)) =
      -word (keys + 3) := by
    clear keysAt
    interval_cases keys <;> decide
  have stop : -word (keys + 3) + (18446744073709551615#64 + -word (sigs - 1)) =
      -word (keys + 3 + sigs) := by
    rw [← BitVec.add_assoc, nextEnd, ← BitVec.sub_eq_add_neg, ← BitVec.neg_add, X86.Counts.add,
      show keys + 3 + 1 + (sigs - 1) = keys + 3 + sigs by omega]
  rv_steps 5 linked ex room [r2, keysAt, flagsAt, r16, r26, r13, less, begin_, policy,
    X86.Counts.signed (n := sigs - 1) (by omega), shifts (n := sigs - 1) (by omega), stop,
    X86.Counts.distance] 284
  refine ⟨_, .refl, by dsimp only; decide, by simp [put_apply, r14], by simp [put_apply], ?_, ?_,
    ?_⟩
  · simp [Regs, dropLive, put_apply, *]
  · slot_changes
  · simp only [Cells, dropSpills, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, by simp⟩ <;> rv_norm [r22, r23, r24, r18]

/-- An iteration starts with the test of its index. The witness version zero
skips the rest. -/
theorem dropHead (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : Regs (dropLive E e d) r) (r14 : r 14 = out) (r15 : r 15 = word (24 * count))
    (pos : 0 < e) (le : e ≤ count) (small : count ≤ 8000512) :
    CheckedArrives p ⟨evalEntry + 10672, r, m⟩ (fun t =>
      Regs (dropLive E e d) t.regs ∧
      if E.version = 0 then t.pc = push ∧ t.regs 1 = evalEntry + 10956 ∧
        t.regs 10 = E.sp + 928#64 ∧ t.regs 11 = out + word (24 * (count - e)) ∧
        Changes (spots E.sp [(928, 32)]) m t.mem ∧ readLE t.mem (E.sp + 956#64) 4 = 0
      else t.pc = evalEntry + 10708 ∧ t.mem = m ∧ t.regs 14 = out ∧
        t.regs 15 = word (24 * count)) := by
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r25, r26, r27⟩ := dropLive_all hold
  rw [show evalEntry + 10672 = Part.body.base + 284 by decide]
  rv_steps 1 linked ex room [r2, r14, r15, r20, r25, quotient (show count ≤ 10000000 by omega),
    fromEnd' le, inRange' pos le (by omega)]
  by_cases base : E.version = 0
  · rv_steps 6 linked ex room [r2, r14, r18, r21, base, beq_self_eq_true, headerOffset]
    refine ⟨_, .refl, ?_, by dsimp only [push]; decide, show Part.body.base + 568#64 = _ by decide,
      by simp [put_apply], by simp [put_apply], by slot_changes, ?_⟩
    swap
    · exact X86.StackReads.cleared _ _ 952#64
    simp [Regs, dropLive, put_apply, *]
  · have other : (E.version == 0#64) = false := beq_eq_false_iff_ne.mpr base
    rv_steps 1 linked ex room [r21, other]
    simp only [show ¬E.version = 0#64 from base, ↓reduceIte]
    refine ⟨_, .refl, ?_, by dsimp only; decide, rfl, by simp [put_apply, r14],
      by simp [put_apply, r15]⟩
    simp [Regs, dropLive, put_apply, *]

/-- The loop goes to the next signature or to the walk. -/
theorem dropNext (linked : Linked p m) (hold : Regs (dropLive E e d) r) (le : e < d)
    (small : d < 2 ^ 24) :
    CheckedArrives p ⟨evalEntry + 10708, r, m⟩ (fun t =>
      t.pc = (if e + 1 = d then evalEntry + 10714 else evalEntry + 10672) ∧ t.mem = m ∧
      Regs (dropLive E (e + 1) d) t.regs ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r25, r26, r27⟩ := dropLive_all hold
  rw [show evalEntry + 10708 = Part.body.base + 320 by decide]
  rv_steps 1 linked ex linked [r25, r8, nextEnd, bne, sameEnd (show e + 1 < 2 ^ 32 by omega)
    (show d < 2 ^ 32 by omega)]
  refine ⟨_, .refl, ?_, rfl, ?_, by simp [put_apply], by simp [put_apply]⟩
  · by_cases h : e + 1 = d
    · simp only [h, ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
      decide
    · simp only [h, ↓reduceIte, decide_false, Bool.not_false]
      decide
  · simp [Regs, dropLive, put_apply, *]

/-- The deletion receives the script object and the pushed signature. -/
theorem dropDelete (linked : Linked p m) (hold : Regs (dropLive E e d) r) :
    CheckedArrives p ⟨evalEntry + 10956, r, m⟩ (fun t =>
      Regs (dropLive E e d) t.regs ∧ t.pc = delete ∧ t.regs 1 = evalEntry + 10964 ∧
      t.regs 10 = E.sp + 896#64 ∧ t.regs 11 = r 10 ∧ t.mem = m) := by
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r25, r26, r27⟩ := dropLive_all hold
  rw [show evalEntry + 10956 = Part.body.base + 568 by decide]
  rv_steps 1 linked ex linked [r22]
  refine ⟨_, .refl, ?_, by dsimp only [delete]; decide, show Part.body.base + 576#64 = _ by decide,
    by simp [put_apply], by simp [put_apply], rfl⟩
  simp [Regs, dropLive, put_apply, *]

/-- The number of deletions matters only for a policy flag. Both ends of the
stack are loaded again. -/
theorem dropCount (linked : Linked p m) (hold : Regs (dropLive E e d) r) {o : Word}
    (at_ : o = 10974 ∨ o = 11002) (read : Span p.readable E.vec 24) (even : E.vec.toNat % 8 = 0)
    (first : readLE m E.vec 8 = out)
    (end_ : readLE m (E.vec + 8#64) 8 = out + word (24 * count)) :
    CheckedArrives p ⟨evalEntry + o, r, m⟩ (fun t => t.pc = evalEntry + 10708 ∧ t.mem = m ∧
      Regs (dropLive E e d) t.regs ∧ t.regs 14 = out ∧ t.regs 15 = word (24 * count)) := by
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r25, r26, r27⟩ := dropLive_all hold
  have a8 := field_access read even 8#64 8 (by decide) (by decide)
  have a0 := first_access read even 8 (by decide) (by decide)
  have finish {f : Nat → Word} (same : Regs (dropLive E e d) f) :
      CheckedArrives p ⟨Part.body.base + 594#64, f, m⟩ (fun t => t.pc = evalEntry + 10708 ∧
        t.mem = m ∧ Regs (dropLive E e d) t.regs ∧ t.regs 14 = out ∧
        t.regs 15 = word (24 * count)) := by
    have f9 := (dropLive_all same).2.2.2.2.1
    rv_steps 1 linked ex linked [f9, first, end_, X86.Counts.distance] 320
    refine ⟨_, .refl, by dsimp only; decide, rfl, ?_, by simp [put_apply], by simp [put_apply]⟩
    have := dropLive_all same
    simp [Regs, dropLive, put_apply, this]
  have test {f : Nat → Word} (same : Regs (dropLive E e d) f) :
      CheckedArrives p ⟨Part.body.base + 586#64, f, m⟩ (fun t => t.pc = evalEntry + 10708 ∧
        t.mem = m ∧ Regs (dropLive E e d) t.regs ∧ t.regs 14 = out ∧
        t.regs 15 = word (24 * count)) := by
    have f23 := (dropLive_all same).2.2.2.2.2.2.2.2.2.2.1
    rv_steps 1 linked ex linked [f23] 594
    split
    · exact finish same
    · rv_steps 1 linked ex linked [f23, bne] 594
      exact finish same
  rcases at_ with rfl | rfl
  · exact joinPath (test hold) (by decide) fun _ done => done
  · rw [show evalEntry + 11002 = Part.body.base + 614 by decide]
    rv_steps 1 linked ex linked [r23] 586
    exact test (by simp [Regs, dropLive, put_apply, *])

/-- The pushed signature is freed if it has a block. -/
theorem dropFree {cap n : Nat} (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : Regs (dropLive E e d) r)
    (field : readLE m (E.sp + 956#64) 4 = word (sizeField cap n)) (inline : cap = 0 → n ≤ 28)
    (small : n < 2 ^ 30) (ptr : cap ≠ 0 → readLE m (E.sp + 928#64) 8 = data) :
    CheckedArrives p ⟨evalEntry + 10964, r, m⟩ (fun t => t.mem = m ∧
      Regs (dropLive E e d) t.regs ∧ if cap = 0 then t.pc = evalEntry + 10974
      else t.pc = HeapService.free.base ∧ t.regs 1 = evalEntry + 11002 ∧ t.regs 10 = data) := by
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r25, r26, r27⟩ := dropLive_all hold
  rw [show evalEntry + 10964 = Part.body.base + 576 by decide]
  by_cases none : cap = 0
  · have short := inline none
    rw [sizeField, ite_eq_left none] at field
    have sign := X86.Counts.signed (n := n) (by omega)
    have value : (word n).toNat = n := X86.Counts.value (by omega)
    rv_steps 1 linked ex room [r2, r26, field, sign, value, show ¬28 < n by omega] 586
    simp only [none, ↓reduceIte]
    refine ⟨_, .refl, rfl, ?_, by dsimp only; decide⟩
    simp [Regs, dropLive, put_apply, *]
  · rw [sizeField, ite_eq_right none] at field
    have sign := X86.Counts.signed (n := n + 29) (by omega)
    have value : (word (n + 29)).toNat = n + 29 := X86.Counts.value (by omega)
    rv_steps 2 linked ex room [r2, r26, field, sign, value, show 28 < n + 29 by omega,
      ptr none] 586
    simp only [none, ↓reduceIte]
    refine ⟨_, .refl, rfl, ?_, by dsimp only [HeapService.base]; decide,
      show Part.body.base + 614#64 = _ by decide, by simp [put_apply]⟩
    simp [Regs, dropLive, put_apply, *]

end BtcLean.Impl.ISA.RV64.CoreEval.Multi
