import BtcLean.Impl.ISA.X86.InterpreterMultiKeysCode

/-!
  # The signature count of CHECKMULTISIG on x86-64

  Checked claims:
  * A signature count outside of 0 to the key count fails with its own
    status.
  * For a valid count the code tests that all operands are there.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec out err alt altEnd : Word}
  {r : Nat → Word} {f : Flags} {count : Nat}

/-- A signature count that is negative or above the key count ends the script. -/
theorem sigsBad {v : Word} {keys : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (value : readLE m (sp + 280#64) 8 = v)
    (keysAt : r 15 = word keys) (few : keys ≤ 20) (bad : keys < v.toNat)
    (out_ : Exits p m sp err alt altEnd) :
    CheckedArrives p ⟨evalEntry + 15871, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (spots sp [(48#64, 4)]) m heap ∧
      Fell fs sp (r 12) alt altEnd (storeLE 4 heap err 8) t) := by
  have full := linked
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 15871 = Part.body.base + 27 by decide]
  have wide : (BitVec.zeroExtend 64 (BitVec.truncate 32 2147483648#64) : Word) = 2147483648#64 := by
    decide
  x86_steps 1 linked ex room [top, frame, value, wide]
  by_cases huge : (2147483648#64 + v) >>> 32 = 0#64
  · simp only [huge, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have built : Changes (spots sp [(48#64, 4)]) m (storeLE 4 m (sp + 48#64) v) := by spot_changes
    have full' := full.changes built (List.forall_mem_singleton.mpr
      (room.store 48#64 4 (by decide)))
    have small : (word keys : Word) ≤ 20#64 := by
      rw [BitVec.le_def, Counts.value (by omega)]
      exact few
    have over : (word keys : Word) < v := by
      rw [BitVec.lt_def, Counts.value (by omega)]
      exact bad
    x86_steps 2 linked ex room [top, frame, keysAt]
    simp only [refusal_fold, refusal_bad (r 14) small over huge, Bool.not_false, ↓reduceIte]
    exact joinPath (exitCount (o := 17395) (c := 8) full' room (by exact top) (by exact frame)
      (out_.changes built (by decide)) (by simp)) (by decide) fun t done => ⟨_, built, done⟩
  · have some' : ((2147483648#64 + v) >>> 32 == 0#64) = false := by simpa using huge
    simp only [some', Bool.not_false, ↓reduceIte]
    exact joinPath (exitCount (o := 17395) (c := 8) full room (by exact top) (by exact frame) out_
      (by simp)) (by decide) fun t done => ⟨_, .refl, done⟩

/-- The exit for missing operands. The low byte of the result is clear already. -/
theorem exitDirty (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (clean : (r 14).truncate 8 = 0#8)
    (out_ : Exits p m sp err alt altEnd) :
    CheckedArrives p ⟨evalEntry + 17358, r, f, m, fs⟩
      (Fell fs sp (r 12) alt altEnd (storeLE 4 m err 17)) := by
  obtain ⟨errAt, some, write, far, altAt, altEndAt⟩ := out_
  have null : (err == 0#64) = false := by simpa using some
  refine enterPart .walk 550 linked (by decide) fun code ex => ?_
  simp only [Part.image] at code ex
  x86_steps 3 code ex room [top, frame, errAt, altAt, altEndAt, null, Bool.false_eq_true,
    StackReads.beyondTop far, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    clean, rfl⟩

/-- The slots that the tests of the signature count change. -/
def sigSlots : List (Word × Nat) := [(40#64, 4), (48#64, 4), (56#64, 4)]

/-- The size test of the stack with a valid signature count. -/
theorem sigsGood {keys sigs : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (value : readLE m (sp + 280#64) 8 = word sigs)
    (keysAt : r 15 = word keys) (few : keys ≤ 20) (good : sigs ≤ keys)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = out + word (24 * count))
    (small : count < 2 ^ 20) (apart : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 24)
    (out_ : Exits p m sp err alt altEnd) :
    CheckedArrives p ⟨evalEntry + 15871, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (spots sp sigSlots) m heap ∧
      if count < keys + 3 + sigs then Fell fs sp (r 12) alt altEnd (storeLE 4 heap err 17) t
      else (readLE heap (sp + 40#64) 4 = word (keys + 3 + sigs) ∧
        readLE heap (sp + 48#64) 4 = word sigs ∧ readLE heap (sp + 56#64) 4 = word (keys + 3)) ∧
        t.pc = evalEntry + 15983 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
        t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ (t.regs 14).truncate 8 = 0#8 ∧
        t.regs 15 = word keys ∧ t.regs 8 = out + word (24 * count) ∧ t.regs 1 = out ∧
        t.regs 9 = word sigs ∧ t.mem = heap) := by
  have full := linked
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 15871 = Part.body.base + 27 by decide]
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have v8 := apart.field 8 8 (by decide)
  have v0 : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 8 := by
    simpa using apart.field 0 8 (by decide)
  have wide : (BitVec.zeroExtend 64 (BitVec.truncate 32 2147483648#64) : Word) = 2147483648#64 := by
    decide
  have range : (2147483648#64 + word sigs) >>> 32 = 0#64 := by
    interval_cases keys <;> interval_cases sigs <;> decide
  have clean := refusal_good (r 14) (k := word keys) (v := word sigs)
    (by rw [BitVec.le_def, Counts.value (by omega)]; exact few)
    (by rw [BitVec.le_def, Counts.value (by omega), Counts.value (by omega)]; exact good)
  have pass : (!BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 0#8)) == 0#64) =
      false := by decide
  have plus : BitVec.zeroExtend 64 (BitVec.truncate 32 (word keys + 3#64)) = word (keys + 3) :=
    sumLow (by omega)
  have total : BitVec.zeroExtend 64 (BitVec.truncate 32 (word (keys + 3) + word sigs)) =
      word (keys + 3 + sigs) := sumLow (by omega)
  x86_steps 3 linked ex room [top, frame, value, wide, range, keysAt, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, refusal_fold, clean, pass]
  have test := signedLess (n := keys + 3 + sigs) (k := count) (by omega) (by omega)
  x86_steps 3 linked ex room [top, frame, vecAt, first, last, keysAt, plus, total,
    StackReads.foreign v8, StackReads.foreign v0, Counts.distance,
    quotientLow (show count < 2 ^ 32 by omega), test]
  have built : Changes (spots sp sigSlots) m (storeLE 4 (storeLE 4 (storeLE 4 m (sp + 48#64)
      (word sigs)) (sp + 56#64) (word (keys + 3))) (sp + 40#64) (word (keys + 3 + sigs))) := by
    spot_changes
  by_cases short : count < keys + 3 + sigs
  · simp only [short, decide_true, ↓reduceIte]
    exact joinPath (exitDirty (full.changes built (room.spots (by decide))) room (by exact top)
      (by exact frame) clean (out_.changes built (by decide))) (by decide)
      fun t done => ⟨_, built, done⟩
  · simp only [short, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, _, built, ⟨?_, ?_, ?_⟩, by dsimp only; decide, rfl,
      top, frame, rfl, rfl, clean, keysAt, rfl, rfl, rfl, rfl⟩
    · x86_norm [Counts.low (show keys + 3 + sigs < 2 ^ 32 by omega)]
    · x86_norm [Counts.low (show sigs < 2 ^ 32 by omega)]
    · x86_norm [Counts.low (show keys + 3 < 2 ^ 32 by omega)]

end BtcLean.Impl.ISA.X86.Interpreter.Multi
