import BtcLean.Impl.ISA.HeapScriptSnoc
import BtcLean.Impl.ISA.X86.InterpreterMultiSigsCode

/-!
  # The loop that removes signatures from the script code on x86-64

  Before BIP143 the script code loses every push of every signature. The
  loop from +16248 visits the signatures from the top of the stack. RBX is
  the negative distance of the signature from the end of the stack, and R13
  its last value.

  Checked claims:
  * The steps before, between and after the calls of one iteration.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec out : Word} {r : Nat → Word} {f : Flags}
  {count d e : Nat}

/-- The loop runs once for each signature. -/
theorem dropStart {keys sigs : Nat} (linked : Linked p m) (nine : r 9 = word sigs)
    (keysAt : r 15 = word keys) (few : keys ≤ 20) (good : sigs ≤ keys) :
    CheckedArrives p ⟨evalEntry + 16206, r, f, m, fs⟩ (fun t =>
      t.fsBase = fs ∧ t.mem = m ∧ (∀ j ∈ [1, 4, 5, 8, 12, 14], t.regs j = r j) ∧
      if sigs = 0 then t.pc = evalEntry + 16300 ∧ t.regs 13 = r 13
      else t.pc = evalEntry + 16248 ∧ t.regs 15 = 12297829382473034411#64 ∧
        t.regs 3 = -word (keys + 3) ∧ t.regs 13 = -word (keys + 3 + sigs)) := by
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 16206 = Part.body.base + 362 by decide]
  have none : (word sigs == 0#64) = decide (sigs = 0) := Counts.same (by omega) (by decide)
  have low : BitVec.zeroExtend 64 (BitVec.truncate 32 (word sigs)) = word sigs :=
    Counts.low (by omega)
  x86_steps 1 linked ex room [nine, keysAt, low, none, decide_eq_true_eq] 404
  by_cases zero : sigs = 0
  · simp only [zero, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, fun _ _ => rfl, by dsimp only; decide, rfl⟩
  simp only [zero, ↓reduceIte]
  have begin : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 4294967293#64) + -word keys)))) =
      -word (keys + 3) := by
    clear nine keysAt
    interval_cases keys <;> decide
  have less : BitVec.zeroExtend 64 (BitVec.truncate 32 (word sigs + 18446744073709551615#64)) =
      word (sigs - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, sigs = j + 1 := ⟨sigs - 1, by omega⟩
    rw [← Counts.add, BitVec.add_assoc, show word 1 + 18446744073709551615#64 = 0 by decide,
      show word j + (0 : Word) = word j from BitVec.add_zero _]
    exact Counts.low (n := j) (by omega)
  have stop : -word (keys + 3) + (18446744073709551615#64 + -word (sigs - 1)) =
      -word (keys + 3 + sigs) := by
    rw [← BitVec.add_assoc, nextEnd, ← BitVec.sub_eq_add_neg, ← BitVec.neg_add, Counts.add,
      show keys + 3 + 1 + (sigs - 1) = keys + 3 + sigs by omega]
  x86_steps 1 linked ex room [nine, keysAt, low, begin, less, stop] 404
  refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, fun j mem => ?_, by dsimp only; decide, ?_, ?_,
    ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [put_apply]
  all_goals simp [put_apply]

/-- An iteration starts with the test of its index. The witness version zero
skips the rest. -/
theorem dropHead {legacy : Bool} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (versionAt : readLE m (sp + 168#64) 4 = if legacy then 0#64 else 1#64)
    (one : r 1 = out) (eight : r 8 = out + word (24 * count)) (inverse : r 15 = 12297829382473034411#64)
    (index : r 3 = -word d) (pos : 0 < d) (le : d ≤ count) (small : count < 2 ^ 20) :
    CheckedArrives p ⟨evalEntry + 16248, r, f, m, fs⟩ (fun t =>
      if legacy then ∃ heap,
        Calling sp fs r heap coreAMD64BuildSignatureScriptBase (evalEntry + 16936) t ∧
        t.regs 7 = sp + 1056#64 ∧ t.regs 6 = out + word (24 * (count - d)) ∧
        Changes (spots sp [(1056, 32)]) m heap ∧ readLE heap (sp + 1084#64) 4 = 0
      else t.pc = evalEntry + 16817 ∧ t.fsBase = fs ∧ t.mem = m ∧
        ∀ j ∈ [1, 3, 4, 5, 8, 12, 13, 14, 15], t.regs j = r j) := by
  have full := linked
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 16248 = Part.body.base + 404 by decide]
  x86_steps 1 linked ex room [one, eight, inverse, index, Counts.distance,
    quotient (show count < 2 ^ 32 by omega), fromEnd' le, inRange' pos le (by omega), ↓reduceIte]
  refine enterPart .walk 0 full (by decide) fun code ex => ?_
  simp only [Part.image] at code ex
  have zero : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide
  have one' : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := by decide
  have differ : (1#64 == 0#64) = false := by decide
  cases legacy
  · simp only [Bool.false_eq_true, ↓reduceIte] at versionAt ⊢
    x86_steps 1 code ex room [frame, versionAt, zero, one', differ, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, fun j mem => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [put_apply]
  · simp only [↓reduceIte] at versionAt ⊢
    x86_steps 4 code ex room [top, frame, versionAt, zero, headerOffset, one, beq_self_eq_true,
      ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, _, ⟨by dsimp only; decide, rfl,
      by rw [linkSlot_eq, show evalEntry + 16936#64 = Part.walk.base + 128#64 by decide], ?_, ?_⟩,
      ?_, ?_, ?_, ?_⟩
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply]
    · simp [put_apply]
    · simp [put_apply]
    · spot_changes
    · exact StackReads.cleared _ sp 1080#64

/-- The loop goes to the next signature or to the walk. -/
theorem dropNext (linked : Linked p m) (index : r 3 = -word d) (last : r 13 = -word e)
    (le : d < e) (small : e < 2 ^ 20) :
    CheckedArrives p ⟨evalEntry + 16817, r, f, m, fs⟩ (fun t =>
      t.pc = (if d + 1 = e then evalEntry + 16830 else evalEntry + 16248) ∧ t.fsBase = fs ∧
      t.mem = m ∧ t.regs 3 = -word (d + 1) ∧
      ∀ j ∈ [1, 4, 5, 8, 12, 13, 14, 15], t.regs j = r j) := by
  have ex := (linked_part linked .walk).2
  replace linked := (linked_part linked .walk).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 16817 = Part.walk.base + 9 by decide]
  x86_steps 1 linked ex room [index, last, nextEnd, sameEnd (show e < 2 ^ 32 by omega)
    (show d + 1 < 2 ^ 32 by omega)]
  have pc : (if (!decide (e = d + 1)) = true then Part.walk.base + 18446744073709551056#64
      else Part.walk.base + 22#64) =
      if d + 1 = e then evalEntry + 16830 else evalEntry + 16248 := by
    by_cases h : d + 1 = e
    · simp only [h, ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
      decide
    · simp only [h, Ne.symm h, ↓reduceIte, decide_false, Bool.not_false]
      decide
  rw [pc]
  have user : (if d + 1 = e then evalEntry + 16830 else evalEntry + 16248).toNat < 2 ^ 47 := by
    split <;> decide
  exact ⟨user, _, .refl, rfl, rfl, rfl, rfl, by simp [put_apply]⟩

/-- The deletion receives the script object and the pushed signature. -/
theorem dropDelete (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) :
    CheckedArrives p ⟨evalEntry + 16936, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m coreAMD64FindAndDeleteBase (evalEntry + 16951) t ∧
      t.regs 7 = sp + 1024#64 ∧ t.regs 6 = r 0) := by
  have ex := (linked_part linked .walk).2
  replace linked := (linked_part linked .walk).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 16936 = Part.walk.base + 128 by decide]
  x86_steps 1 linked ex room [top, frame]
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
      by rw [linkSlot_eq, show evalEntry + 16951#64 = Part.walk.base + 143#64 by decide], ?_, ?_⟩,
      ?_, ?_⟩
  · rw [linkSlot_eq]; rfl
  all_goals simp [calleeSaved, put_apply]

/-- The count of the deletion matters only for a policy flag. Both ends of the
stack are loaded again. -/
theorem dropCount {flags last : Word} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (flagsAt : readLE m (sp + 104#64) 4 = flags)
    (policy : flags &&& 65536#64 = 0#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24) (first : readLE m vec 8 = out)
    (end_ : readLE m (vec + 8#64) 8 = last) :
    CheckedArrives p ⟨evalEntry + 16960, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 16817 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs 1 = out ∧ t.regs 8 = last ∧
      ∀ j ∈ 4 :: calleeSaved, t.regs j = r j) := by
  have ex := (linked_part linked .walk).2
  replace linked := (linked_part linked .walk).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 16960 = Part.walk.base + 152 by decide]
  have r8' : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0' : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have finish {f : Flags} : CheckedArrives p ⟨Part.walk.base + 168#64, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 16817 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs 1 = out ∧ t.regs 8 = last ∧
      ∀ j ∈ 4 :: calleeSaved, t.regs j = r j) := by
    x86_steps 1 linked ex room [frame, vecAt, first, end_] 9
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl, rfl,
      by simp [calleeSaved, put_apply]⟩
  x86_steps 1 linked ex room [frame] 168
  split
  · exact finish
  · have zero : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) : Word) = 0#64 := by decide
    x86_steps 1 linked ex room [frame, flagsAt, policy, zero, beq_self_eq_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] 168
    exact finish

/-- The pushed signature is freed if it has a block. -/
theorem dropFree {data : Word} {cap n : Nat} (linked : Linked p m)
    (room : StackRoom p 65760 1856 0 sp) (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (field : readLE m (sp + 1084#64) 4 = word (sizeField cap n)) (inline : cap = 0 → n ≤ 28)
    (small : n < 2 ^ 31) (ptr : cap ≠ 0 → readLE m (sp + 1056#64) 8 = data) :
    CheckedArrives p ⟨evalEntry + 16951, r, f, m, fs⟩ (fun t =>
      if cap = 0 then t.pc = evalEntry + 16960 ∧ t.fsBase = fs ∧ t.regs = r ∧ t.mem = m
      else ∃ heap, Calling sp fs r heap (HeapService.free).base (evalEntry + 17013) t ∧
        t.regs 7 = data ∧ Changes (spots sp [(32, 4)]) m heap) := by
  have ex := (linked_part linked .walk).2
  replace linked := (linked_part linked .walk).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 16951 = Part.walk.base + 143 by decide]
  by_cases none : cap = 0
  · have short := inline none
    rw [sizeField, ite_eq_left none] at field
    have low := Counts.low (n := n) (by omega)
    have value := Counts.value (n := n) (by omega)
    have direct := Counts.inline (n := n) (by omega)
    x86_steps 1 linked ex room [frame, field, low, value, direct, short, Counts.low28, decide_true,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte] 152
    refine ⟨by dsimp only; decide, _, .refl, ?_⟩
    dsimp only
    rw [ite_eq_left none]
    exact ⟨by decide, rfl, rfl, rfl⟩
  · rw [sizeField, ite_eq_right none] at field
    have ptr := ptr none
    have low := Counts.low (n := n + 29) (by omega)
    have value := Counts.value (n := n + 29) (by omega)
    have direct := Counts.inline (n := n + 29) (by omega)
    x86_steps 3 linked ex room [top, frame, field, ptr, low, value, direct, Counts.biased,
      Counts.low28, Bool.not_false, Bool.false_eq_true, ↓reduceIte] 152
    refine ⟨by dsimp only; decide, _, .refl, ?_⟩
    dsimp only
    rw [ite_eq_right none]
    refine ⟨_, ⟨by dsimp only; decide, rfl,
      by rw [linkSlot_eq, show evalEntry + 17013#64 = Part.walk.base + 205#64 by decide], ?_, ?_⟩,
      ?_, by spot_changes⟩
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply]
    · simp [put_apply]

/-- The count is loaded again after the release. -/
theorem dropBack (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) :
    CheckedArrives p ⟨evalEntry + 17013, r, f, m, fs⟩ (fun t => t.pc = evalEntry + 16960 ∧
      t.fsBase = fs ∧ (∀ j ∈ 4 :: calleeSaved, t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linked_part linked .walk).2
  replace linked := (linked_part linked .walk).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 17013 = Part.walk.base + 205 by decide]
  x86_steps 1 linked ex room [frame] 152
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    by simp [calleeSaved, put_apply], rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter.Multi
