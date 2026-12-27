import BtcLean.Impl.ISA.Slices
import BtcLean.Impl.ISA.X86.InterpreterNumberCode

/-!
  # Script number bytes that need a larger block on x86-64

  When the block is full, the function requests twice its size, stores the
  new byte, moves the older bytes and releases the old block. It has two
  copies of this code: one for a byte of the magnitude and one for the sign.
  Both follow the same sequence of calls.

  Checked claims:
  * A byte with room in the block is stored behind the others.
  * The request has twice the old size, and one byte if there was no block.
  * Each step passes the arguments that the next call needs.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core (grown)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp dst d : Word} {r g : Nat → Word}
  {f : Flags} {len cap rest : Nat}

/-- The listed slots hold the same values in both memories. -/
def Spills (sl : List (Word × Nat)) (sp : Word) (m heap : Memory) : Prop :=
  ∀ z ∈ sl, readLE heap (sp + z.1) z.2 = readLE m (sp + z.1) z.2

/-- The code around the three calls that append `byte` to the full block
`d` of `len` bytes. The first call returned the new block. `Q` holds at the
end for the address of that block. -/
def GrowthCode (p : Permissions) (fs sp d : Word) (len : Nat) (byte : UInt8)
    (sl : List (Word × Nat)) (q : Nat → Word) (m : Memory) (b1 b2 b3 : Word)
    (Q : Word → State → Prop) : Prop :=
  ∀ w, CallSite (sp + 18446744073709551488#64) fs q b1 w → Spills sl sp m w.mem →
    NumberLinked p w.mem → UserSpan p.writable (w.regs 0 + word len) 1 →
    Apart (sp - BitVec.ofNat 64 65760, 67616) (w.regs 0 + word len, 1) →
    CheckedArrives p w (fun t =>
      Changes ((w.regs 0 + word len, 1) :: spots sp sl) w.mem t.mem ∧
      t.mem (w.regs 0 + word len) = byte.toBitVec ∧
      if len = 0 then Q (w.regs 0) t else
        ∃ heap2 q2, Calling (sp + 18446744073709551488#64) fs q2 heap2 (HeapService.move).base b2
            t ∧ t.regs 7 = w.regs 0 ∧ t.regs 6 = d ∧ t.regs 2 = word len ∧
          ∀ w2, CallSite (sp + 18446744073709551488#64) fs q2 b2 w2 → w2.regs 0 = w.regs 0 →
            Spills sl sp t.mem w2.mem → NumberLinked p w2.mem →
            CheckedArrives p w2 (fun t2 => ∃ heap3 q3, Changes (spots sp sl) w2.mem t2.mem ∧
              Calling (sp + 18446744073709551488#64) fs q3 heap3 (HeapService.delete).base b3
                t2 ∧ t2.regs 7 = d ∧ t2.regs 6 = word len ∧
              ∀ w3, CallSite (sp + 18446744073709551488#64) fs q3 b3 w3 →
                Spills sl sp t2.mem w3.mem → NumberLinked p w3.mem →
                CheckedArrives p w3 (fun t3 => Changes (spots sp sl) w3.mem t3.mem ∧
                  Q (w.regs 0) t3)))

/-- The slots that hold values while a byte of the magnitude is appended. -/
def loopSlots : List (Word × Nat) :=
  [(18446744073709551480#64, 8), (18446744073709551488#64, 8), (18446744073709551504#64, 8),
    (18446744073709551512#64, 8), (18446744073709551520#64, 8), (18446744073709551528#64, 8),
    (18446744073709551536#64, 8)]

/-- One more byte of the magnitude is in the block. -/
def Appended (fs sp dst : Word) (len cap rest : Nat) (d : Word) (t : State) : Prop :=
  t.pc = coreAMD64ScriptNumBase + (if rest / 256 = 0 then 320 else 165) ∧ t.fsBase = fs ∧
    Digits sp dst d (len + 1) cap t.regs ∧ t.regs 3 = word (rest / 256)

/-- The rest of the magnitude after a byte. -/
private theorem shifted (small : rest < 2 ^ 32) : word rest >>> 8 = word (rest / 256) ∧
    (word (rest / 256) == 0#64) = decide (rest / 256 = 0) := by
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Counts.value (by omega), Counts.value (by omega),
      Nat.shiftRight_eq_div_pow]
  · exact Counts.same (k := 0) (by omega) (by decide)

/-- The byte that is stored. -/
private theorem low_byte (small : rest < 2 ^ 32) :
    (word rest).truncate 8 = (UInt8.ofNat (rest % 256)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Counts.value
    (show rest < 2 ^ 64 by omega), UInt8.toNat_toBitVec, UInt8.toNat_ofNat']
  omega

/-- One heap byte and then slots of the frame. -/
theorem heapFirst {sl : List (Word × Nat)} {a v : Word} {heap : Memory}
    (h : Changes (spots sp sl) (storeLE 1 m a v) heap) :
    Changes ((a, 1) :: spots sp sl) m heap :=
  (changes_first .refl List.mem_cons_self (by decide)).trans
    (h.mono fun _ mem => List.mem_cons_of_mem _ mem)

/-- The stored byte. -/
theorem heapByte (a v : Word) : (storeLE 1 m a v) a = v.truncate 8 := by
  simpa [word] using storeLE_byte (n := 1) (i := 0) m a v (by decide) (by decide)

/-- A store to the frame keeps it. -/
theorem heapKept {a : Word}
    (away : Apart (sp - BitVec.ofNat 64 65760, 67616) (a, 1)) (h : Memory) (o v : Word)
    (fit : (o + BitVec.ofNat 64 65760).toNat + 8 ≤ 67616) : storeLE 8 h (sp + o) v a = h a := by
  have := StackReads.foreign (m := h) (v := v) away.reads o fit
  simpa [Btcd.RiscV.readByte] using congrArg (BitVec.truncate 8) this

/-- The place of the next byte. -/
theorem advance (d : Word) (len : Nat) : d + (word len + 1#64) = d + word (len + 1) :=
  congrArg (d + ·) (Counts.add len 1)

/-- A small count is not negative. -/
theorem countSign (small : len < 2 ^ 32) : (word len).toInt = len := by
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [Counts.value (by omega)]; omega),
    Counts.value (by omega)]

/-- The size of the larger block. -/
theorem doubled (some : 0 < len) (limit : len ≤ 4) : word len + word len = word (2 * len) ∧
    (decide ((word (2 * len)).toNat < (9223372036854775807#64).toNat) ||
      word (2 * len) == 9223372036854775807#64) = true ∧
    decide ((word (2 * len)).toNat < (word len).toNat) = false := by
  refine ⟨by rw [Counts.add, two_mul], ?_, ?_⟩
  · rw [Counts.value (by omega), decide_eq_true (by simp; omega), Bool.true_or]
  · rw [Counts.value (by omega), Counts.value (by omega)]
    simp
    omega

/-- A byte with room in the block. -/
theorem numberRoom (linked : NumberLinked p m) (room : StackRoom p 65760 1856 0 sp)
    (held : Digits sp dst d len cap r) (three : r 3 = word rest) (small : rest < 2 ^ 32)
    (some : len < cap) (limit : cap ≤ 8) (write : UserSpan p.writable (d + word len) 1)
    (away : Apart (sp - BitVec.ofNat 64 65760, 67616) (d + word len, 1)) :
    CheckedArrives p ⟨coreAMD64ScriptNumBase + 165, r, f, m, fs⟩ (fun t =>
      Appended fs sp dst len cap rest d t ∧
      Changes ((d + word len, 1) :: spots sp loopSlots) m t.mem ∧
      t.mem (d + word len) = (UInt8.ofNat (rest % 256)).toBitVec) := by
  obtain ⟨linked, ex⟩ := linked
  obtain ⟨r4, r12, r15, r1, r5⟩ := held
  have full : (d + word len == d + word cap) = false := by
    rw [beq_eq_false_iff_ne]
    intro eq
    have eq := congrArg (fun x => x - d) eq
    simp only [Counts.span] at eq
    have := congrArg BitVec.toNat eq
    rw [Counts.value (by omega), Counts.value (by omega)] at this
    omega
  obtain ⟨shift, last⟩ := shifted small
  x86_steps 4 linked ex room [r4, r1, r5, three, full, shift, last, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte] 165 320
  refine ⟨?_, _, .refl, ⟨?_, rfl, ⟨r4, r12, r15, advance d len, r5⟩, rfl⟩,
    heapFirst (by spot_changes), ?_⟩
  · dsimp only
    split <;> decide
  · by_cases none : rest / 256 = 0 <;> simp [none]
  · exact (heapKept away _ _ _ (by decide)).trans ((heapByte _ _).trans (low_byte small))

/-- The new block is installed. -/
private theorem numberInstall {new : Word} (linked : NumberLinked p m)
    (room : StackRoom p 65760 1856 0 sp) (r4 : r 4 = sp + 18446744073709551488#64)
    (three : r 3 = word rest) (r12 : r 12 = dst) (small : rest < 2 ^ 32)
    (size : readLE m (sp + 18446744073709551488#64) 8 = word (grown len))
    (block : readLE m (sp + 18446744073709551512#64) 8 = new)
    (place : readLE m (sp + 18446744073709551504#64) 8 = new + word (len + 1)) :
    CheckedArrives p ⟨coreAMD64ScriptNumBase + 419, r, f, m, fs⟩ (fun t =>
      Changes (spots sp loopSlots) m t.mem ∧ Appended fs sp dst len (grown len) rest new t) := by
  obtain ⟨linked, ex⟩ := linked
  obtain ⟨shift, last⟩ := shifted small
  by_cases more : rest / 256 = 0
  · rw [decide_eq_true more] at last
    x86_steps 6 linked ex room [r4, three, r12, size, block, place, shift, last, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte] 165 320
    exact ⟨by dsimp only; decide, _, .refl, by spot_changes, by simp [more], rfl,
      ⟨r4, r12, rfl, rfl, BitVec.add_comm _ _⟩, rfl⟩
  · rw [decide_eq_false more] at last
    x86_steps 5 linked ex room [r4, three, r12, size, block, place, shift, last, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte] 165 320
    exact ⟨by dsimp only; decide, _, .refl, by spot_changes, by simp [more], rfl,
      ⟨r4, r12, rfl, rfl, BitVec.add_comm _ _⟩, rfl⟩

/-- The old block is released. -/
private theorem numberRelease {new : Word} (linked : NumberLinked p m)
    (room : StackRoom p 65760 1856 0 sp) (r4 : r 4 = sp + 18446744073709551488#64)
    (three : r 3 = word rest) (r5 : r 5 = d + word len) (r12 : r 12 = dst) (r15 : r 15 = d)
    (zero : r 0 = new) (small : rest < 2 ^ 32)
    (size : readLE m (sp + 18446744073709551488#64) 8 = word (grown len))
    (place : readLE m (sp + 18446744073709551504#64) 8 = new + word (len + 1)) :
    CheckedArrives p ⟨coreAMD64ScriptNumBase + 387, r, f, m, fs⟩ (fun t => ∃ heap q,
      Changes (spots sp loopSlots) m t.mem ∧
      Calling (sp + 18446744073709551488#64) fs q heap (HeapService.delete).base
        (coreAMD64ScriptNumBase + 419) t ∧ t.regs 7 = d ∧ t.regs 6 = word len ∧
      ∀ w, CallSite (sp + 18446744073709551488#64) fs q (coreAMD64ScriptNumBase + 419) w →
        Spills loopSlots sp t.mem w.mem → NumberLinked p w.mem →
        CheckedArrives p w (fun t3 => Changes (spots sp loopSlots) w.mem t3.mem ∧
          Appended fs sp dst len (grown len) rest new t3)) := by
  obtain ⟨linked, ex⟩ := linked
  x86_steps 3 linked ex room [r4, three, r5, r15, zero, place, Counts.span, Counts.distance]
  refine ⟨by dsimp only; decide, _, .refl, _, _, by spot_changes,
    ⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq, BitVec.add_assoc]; rfl,
      by rw [linkSlot_eq, BitVec.add_assoc]; rfl, fun _ _ => rfl⟩, rfl, rfl, ?_⟩
  intro w site spills linked
  obtain ⟨pcW, rw', f, m1, fsW⟩ := w
  obtain ⟨pc, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pc tls
  have regs := calleeSaved_all.mp kept
  refine numberInstall linked room top (regs.1.trans three) (regs.2.2.1.trans r12) small
    ((spills (18446744073709551488#64, 8) (by simp [loopSlots])).trans ?_)
    ((spills (18446744073709551512#64, 8) (by simp [loopSlots])).trans ?_)
    ((spills (18446744073709551504#64, 8) (by simp [loopSlots])).trans ?_)
  all_goals x86_norm [size]

/-- The code after the request for a byte of the magnitude. -/
private theorem numberAppend (room : StackRoom p 65760 1856 0 sp) {q : Nat → Word}
    (regs : q 3 = word rest ∧ q 5 = d + word len ∧ q 12 = dst ∧ q 13 = word len ∧
      q 14 = BitVec.zeroExtend 64 (BitVec.truncate 32 (word rest)) ∧ q 15 = d)
    (size : readLE m (sp + 18446744073709551488#64) 8 = word (grown len))
    (small : rest < 2 ^ 32) (limit : len ≤ 4) (null : len = 0 ↔ d = 0) :
    GrowthCode p fs sp d len (UInt8.ofNat (rest % 256)) loopSlots q m
      (coreAMD64ScriptNumBase + 262) (coreAMD64ScriptNumBase + 387)
      (coreAMD64ScriptNumBase + 419) (Appended fs sp dst len (grown len) rest) := by
  intro w site spills linked write away
  obtain ⟨q3, q5, q12, q13, q14, q15⟩ := regs
  obtain ⟨pcW, r, f, m1, fsW⟩ := w
  obtain ⟨pc, r4, kept, tls, df⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨r3, r5, r12, r13, r14, r15⟩ := calleeSaved_all.mp kept
  rw [q3] at r3
  rw [q5] at r5
  rw [q12] at r12
  rw [q13] at r13
  rw [q14] at r14
  rw [q15] at r15
  have size1 := (spills (18446744073709551488#64, 8) (by simp [loopSlots])).trans size
  obtain ⟨linked, ex⟩ := linked
  have none := Counts.same (n := len) (k := 0) (by omega) (by decide)
  rw [show word 0 = 0#64 from rfl] at none
  obtain ⟨shift, last⟩ := shifted small
  have sign := countSign (len := len) (by omega)
  have past (h : Memory) (o v : Word) (fit : (o + BitVec.ofNat 64 65760).toNat + 8 ≤ 67616) :
      readLE (storeLE 1 h (r 0 + word len) v) (sp + o) 8 = readLE h (sp + o) 8 :=
    StackReads.beyondTop away.symm.reads o (by decide) fit
  by_cases zero : len = 0
  · rw [decide_eq_true zero] at none
    have positive : decide (0 < (word len).toInt) = false := by
      rw [sign]
      exact decide_eq_false (by omega)
    by_cases more : rest / 256 = 0
    · rw [decide_eq_true more] at last
      x86_steps 8 linked ex room [r4, r3, r5, r12, r13, r14, r15, none, null.mp zero, past,
        size1, shift, last, positive, beq_self_eq_true, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte] 165 320
      refine ⟨by dsimp only; decide, _, .refl, heapFirst (by spot_changes), ?_, ?_⟩
      · refine (heapKept away _ _ _ (by decide)).trans ((heapKept away _ _ _ (by decide)).trans
          ((heapKept away _ _ _ (by decide)).trans ((heapByte _ _).trans ?_)))
        simpa using low_byte small
      · rw [ite_eq_left zero]
        exact ⟨by simp [more], rfl, ⟨r4, r12, rfl, advance _ _, BitVec.add_comm _ _⟩, rfl⟩
    · rw [decide_eq_false more] at last
      x86_steps 7 linked ex room [r4, r3, r5, r12, r13, r14, r15, none, null.mp zero, past,
        size1, shift, last, positive, beq_self_eq_true, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte] 165 320
      refine ⟨by dsimp only; decide, _, .refl, heapFirst (by spot_changes), ?_, ?_⟩
      · refine (heapKept away _ _ _ (by decide)).trans ((heapKept away _ _ _ (by decide)).trans
          ((heapKept away _ _ _ (by decide)).trans ((heapByte _ _).trans ?_)))
        simpa using low_byte small
      · rw [ite_eq_left zero]
        exact ⟨by simp [more], rfl, ⟨r4, r12, rfl, advance _ _, BitVec.add_comm _ _⟩, rfl⟩
  · rw [decide_eq_false zero] at none
    have positive : decide (0 < (word len).toInt) = true := by
      rw [sign]
      exact decide_eq_true (by omega)
    x86_steps 4 linked ex room [r4, r3, r5, r12, r13, r14, r15, none, past, size1,
      shift, last, positive, beq_self_eq_true, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte] 165 320
    refine ⟨by dsimp only; decide, _, .refl, heapFirst (by spot_changes), ?_, ?_⟩
    · refine (heapKept away _ _ _ (by decide)).trans ((heapKept away _ _ _ (by decide)).trans
        ((heapByte _ _).trans ?_))
      simpa using low_byte small
    rw [ite_eq_right zero]
    refine ⟨_, _, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq, BitVec.add_assoc]; rfl, by rw [linkSlot_eq, BitVec.add_assoc]; rfl,
      fun _ _ => rfl⟩, rfl, rfl, rfl, ?_⟩
    intro w site at_ spills linked
    obtain ⟨pcW, r', f, m2, fsW⟩ := w
    obtain ⟨pc, top, kept, tls, df⟩ := site
    dsimp only at *
    subst pc tls
    have regs := calleeSaved_all.mp kept
    refine numberRelease linked room top (regs.1.trans r3) (regs.2.1.trans r5)
      (regs.2.2.1.trans r12) (regs.2.2.2.2.2.trans r15) at_ small
      ((spills (18446744073709551488#64, 8) (by simp [loopSlots])).trans ?_)
      ((spills (18446744073709551504#64, 8) (by simp [loopSlots])).trans ?_)
    · x86_norm [past, size1]
    · x86_norm [advance]

/-- A byte of the magnitude and a full block. -/
theorem numberGrow (linked : NumberLinked p m) (room : StackRoom p 65760 1856 0 sp)
    (held : Digits sp dst d len len r) (three : r 3 = word rest) (small : rest < 2 ^ 32)
    (limit : len ≤ 4) (null : len = 0 ↔ d = 0) :
    CheckedArrives p ⟨coreAMD64ScriptNumBase + 165, r, f, m, fs⟩ (fun t => ∃ heap q,
      Calling (sp + 18446744073709551488#64) fs q heap (HeapService.new).base
        (coreAMD64ScriptNumBase + 262) t ∧ t.regs 7 = word (grown len) ∧
      Changes (spots sp loopSlots) m t.mem ∧
      GrowthCode p fs sp d len (UInt8.ofNat (rest % 256)) loopSlots q t.mem
        (coreAMD64ScriptNumBase + 262) (coreAMD64ScriptNumBase + 387)
        (coreAMD64ScriptNumBase + 419) (Appended fs sp dst len (grown len) rest)) := by
  obtain ⟨linked, ex⟩ := linked
  obtain ⟨r4, r12, r15, r1, r5⟩ := held
  have huge : (word len == 9223372036854775807#64) = false := by
    have := Counts.same (n := len) (k := 9223372036854775807) (by omega) (by decide)
    rw [show word 9223372036854775807 = 9223372036854775807#64 from rfl] at this
    rw [this]
    simp
    omega
  have none := Counts.same (n := len) (k := 0) (by omega) (by decide)
  rw [show word 0 = 0#64 from rfl] at none
  -- the request
  suffices request : CheckedArrives p ⟨coreAMD64ScriptNumBase + 165, r, f, m, fs⟩ (fun t =>
      ∃ heap q, Calling (sp + 18446744073709551488#64) fs q heap (HeapService.new).base
        (coreAMD64ScriptNumBase + 262) t ∧ t.regs 7 = word (grown len) ∧
      Changes (spots sp loopSlots) m t.mem ∧ (q 3 = word rest ∧ q 5 = d + word len ∧ q 12 = dst ∧
        q 13 = word len ∧ q 14 = BitVec.zeroExtend 64 (BitVec.truncate 32 (word rest)) ∧ q 15 = d) ∧
      readLE t.mem (sp + 18446744073709551488#64) 8 = word (grown len)) by
    obtain ⟨valid, t, path, heap, q, call, count, keep, regs, size⟩ := request
    refine ⟨valid, t, path, heap, q, call, count, keep, ?_⟩
    exact numberAppend room regs size small limit null
  by_cases zero : len = 0
  · rw [decide_eq_true zero] at none
    x86_steps 5 linked ex room [r4, r1, r5, r15, three, none, huge, beq_self_eq_true, Bool.not_true,
      Bool.not_false, Counts.span, Counts.distance, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, _, _, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq, BitVec.add_assoc]; rfl, by rw [linkSlot_eq, BitVec.add_assoc]; rfl,
      fun _ _ => rfl⟩, ?_, by spot_changes, ⟨three, r5, r12, rfl, rfl, r15⟩, ?_⟩
    · subst zero
      exact (by decide : (1#64 : Word) = word (grown 0))
    · subst zero
      exact (StackReads.skip _ _ (by decide)).trans ((StackReads.eight _ _ _).trans (by decide))
  · rw [decide_eq_false zero] at none
    have size : grown len = 2 * len := by unfold grown; omega
    obtain ⟨twice, most, carry⟩ := doubled (Nat.pos_of_ne_zero zero) limit
    x86_steps 6 linked ex room [r4, r1, r5, r15, three, none, huge, beq_self_eq_true, Bool.not_true,
      Bool.not_false, Counts.span, Counts.distance, Bool.false_eq_true, ↓reduceIte, twice, most,
      carry, true_and, put_apply, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff]
    refine ⟨by dsimp only; decide, _, .refl, _, _, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq, BitVec.add_assoc]; rfl, by rw [linkSlot_eq, BitVec.add_assoc]; rfl,
      fun _ _ => rfl⟩, ?_, by spot_changes, ⟨three, r5, r12, rfl, rfl, r15⟩, ?_⟩
    · exact congrArg word size.symm
    · x86_norm [size]

end BtcLean.Impl.ISA.X86.Interpreter
