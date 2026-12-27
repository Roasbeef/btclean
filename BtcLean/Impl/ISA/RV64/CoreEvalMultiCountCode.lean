import BtcLean.Impl.ISA.CoreOpcodeImages
import BtcLean.Impl.ISA.RV64.CoreCalling
import BtcLean.Impl.ISA.RV64.CoreEvalLoopCode
import BtcLean.Impl.ISA.RV64.CoreEvalMultiCounts
import BtcLean.Impl.ISA.RV64.CoreEvalMultiPieces

/-!
  # The entry of CHECKMULTISIG on RV64

  Checked claims:
  * The machine steps up to the first number and of the two tests before it.
  * The error exits before the script code is copied.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp vec out err version alt altEnd : Word}
  {r : Nat → Word} {count : Nat}

/-- What the error exits need. -/
structure Exits (p : Permissions) (m : Memory) (sp err alt altEnd : Word) : Prop where
  /-- The pointer to the status word is not null. -/
  some : err ≠ 0
  /-- The status word can be written. -/
  write : DataAccess p.writable err 4
  /-- The start of the alternative stack. -/
  altAt : readLE m (sp + 336#64) 8 = alt
  /-- The end of the alternative stack. -/
  altEndAt : readLE m (sp + 344#64) 8 = altEnd

/-- Stores to other slots do not matter for the exits. -/
theorem Exits.changes {heap : Memory} {os : List (Word × Nat)} (h : Exits p m sp err alt altEnd)
    (keep : Changes (spots sp os) m heap)
    (gap : ∀ o ∈ os, SlotsApart o (336#64, 8) ∧ SlotsApart o (344#64, 8)) :
    Exits p heap sp err alt altEnd := by
  have cell (o : Word) (sep : ∀ z ∈ os, SlotsApart z (o, 8)) :
      readLE heap (sp + o) 8 = readLE m (sp + o) 8 :=
    keep.read (Clear.apart (r := (sp + o, 8)) (List.forall_mem_map.mpr
      fun z mem => (sep z mem).spots))
  exact ⟨h.some, h.write, (cell _ fun z mem => (gap z mem).1).trans h.altAt,
    (cell _ fun z mem => (gap z mem).2).trans h.altEndAt⟩

/-- The error exits before the script code is copied. -/
theorem exitCount {g : Nat → Word} (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (same : ∀ j ∈ [2, 3, 4], r j = g j) (top : r 2 = sp) (errAt : r 19 = err)
    (out_ : Exits p m sp err alt altEnd)
    (o c : Nat) (place : (o, c) ∈ [(14188, 17), (11102, 9), (15754, 6), (15774, 17), (14108, 8),
      (15264, 17)]) :
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 o, r, m⟩
      (FailedAt g altEnd alt (storeLE 4 m err (word c))) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    at same
  obtain ⟨some, write, altAt, altEndAt⟩ := out_
  have null : (err == 0#64) = false := by simpa using some
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at place
  rcases place with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine enterPart .early 80 linked (by decide) fun code ex => ?_
    simp only [Part.image] at code ex
    rv_steps 3 code ex room [top, errAt, altAt, altEndAt, null]
    exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply, same], rfl, rfl, rfl, rfl⟩
  · refine enterPart .leave 0 linked (by decide) fun code ex => ?_
    simp only [Part.image] at code ex
    rv_steps 3 code ex room [top, errAt, altAt, altEndAt, null]
    exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply, same], rfl, rfl, rfl, rfl⟩
  · refine enterPart .many 0 linked (by decide) fun code ex => ?_
    simp only [Part.image] at code ex
    rv_steps 3 code ex room [top, errAt, altAt, altEndAt, null]
    exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply, same], rfl, rfl, rfl, rfl⟩
  · refine enterPart .many 20 linked (by decide) fun code ex => ?_
    simp only [Part.image] at code ex
    rv_steps 3 code ex room [top, errAt, altAt, altEndAt, null]
    exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply, same], rfl, rfl, rfl, rfl⟩
  · refine enterPart .early 0 linked (by decide) fun code ex => ?_
    simp only [Part.image] at code ex
    rv_steps 3 code ex room [top, errAt, altAt, altEndAt, null]
    exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply, same], rfl, rfl, rfl, rfl⟩
  · refine enterPart .short 138 linked (by decide) fun code ex => ?_
    simp only [Part.image] at code ex
    rv_steps 3 code ex room [top, errAt, altAt, altEndAt, null]
    exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply, same], rfl, rfl, rfl, rfl⟩

/-- The stack is not empty, and the first number is read. -/
theorem enter (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (vecAt : r 9 = vec) (errAt : r 19 = err) (versionAt : r 21 = version)
    (legacy : version = 0 ∨ version = 1) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = out + word (24 * count))
    (small : count ≤ 8000512) (minimal : readLE m (sp + 104#64) 8 = 0)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8)
    (out_ : Exits p m sp err alt altEnd) :
    CheckedArrives p ⟨evalEntry + 2060, r, m⟩ (fun t =>
      if count = 0 then FailedAt r altEnd alt (storeLE 4 m err 17) t
      else Calling sp (put r 20 third) m coreRV64ReadNumberBase (evalEntry + 2114) t ∧
        t.regs 10 = sp + 296#64 ∧ t.regs 11 = out + word (24 * (count - 1)) ∧ t.regs 12 = 0 ∧
        t.regs 13 = 4) := by
  have full := linked
  have ex := (linked_part linked .count).2
  replace linked := (linked_part linked .count).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 2060 = Part.count.base + 0 by decide]
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have at_ : Part.count.base + 2796652#64 = thirdAt := by decide
  have script : (version == 3#64) = false := by rcases legacy with rfl | rfl <;> decide
  have over := signedOver (n := count) (k := 0) (by omega) (by decide)
  rv_steps 2 linked ex room [top, vecAt, versionAt, first, last, minimal, script, bne, at_, ratio,
    X86.Counts.distance, quotient (show count ≤ 10000000 by omega),
    X86.Counts.signed (n := count) (by omega), over, decide_eq_true_eq]
  by_cases none : count = 0
  · simp only [none, lt_irrefl, ↓reduceIte]
    rv_steps 1 linked ex room [top]
    exact joinPath (exitCount (o := 14188) (c := 17) full room (by simp [put_apply]) (by exact top)
      (by exact errAt) out_ (by simp)) (by decide) fun t done => done
  · simp only [Nat.pos_of_ne_zero none, none, ↓reduceIte]
    rv_steps 1 linked ex room [top, minimal]
    have back : out + (word (24 * count) + 18446744073709551592#64) =
        out + word (24 * (count - 1)) := by
      obtain ⟨j, rfl⟩ : ∃ j, count = j + 1 := ⟨count - 1, by omega⟩
      rw [show 24 * (j + 1) = 24 * j + 24 by ring, ← X86.Counts.add, Nat.add_sub_cancel,
        BitVec.add_assoc]
      exact congrArg (out + ·) (BitVec.add_zero _)
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, show Part.count.base + 54#64 = _ by decide, top,
      by simp [saved, put_apply]⟩, rfl, back, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval.Multi
