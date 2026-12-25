import BtcLean.Impl.ISA.RV64.CoreDeletePiece

/-!
  # Finding room for the rest of the script on RV64

  After a match the scan ends with a copy of the bytes that it could not
  read as opcodes. FindAndDelete makes room for them as it does in the scan,
  with other registers.

  Checked claims:
  * With room left the code reaches the common copy at +584.
  * A full result leads to one request with the new capacity.
  * After the request the result has its new address and capacity.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)
open X86 (Slots Counts.low Counts.value Counts.signed Counts.add Counts.same Counts.distance)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {g r : Nat → Word}
  {sp script src data a : Word} {cap size found n : Nat}

/-- The registers while the rest of the script waits. -/
structure TailWaits (g r : Nat → Word) (sp script src : Word) (found n : Nat) : Prop where
  /-- The stack pointer. -/
  top : r 2 = sp
  /-- S0: the rest of the script. -/
  first : r 8 = src
  /-- S1: its length. -/
  raw : r 9 = word n
  /-- S2: the same after a sign extension. -/
  rest : r 18 = word n
  /-- S3: the number of matches. -/
  found : r 19 = word found
  /-- S7: the end of the script. -/
  last : r 23 = src + word n
  /-- S8: the script object. -/
  script : r 24 = script
  /-- The global pointer is the caller's. -/
  global : r 3 = g 3
  /-- The thread pointer is the caller's. -/
  thread : r 4 = g 4

/-- The registers survive a call. -/
theorem TailWaits.call {t : Nat → Word} (h : TailWaits g r sp script src found n)
    (top : t 2 = r 2) (kept : ∀ j ∈ saved, t j = r j) : TailWaits g t sp script src found n := by
  rw [saved_all] at kept
  obtain ⟨r2, r8, r9, r18, r19, r23, r24, r3, r4⟩ := h
  constructor <;> simp [*]

/-- The empty shift that precedes the copy to `dst`. -/
structure TailCall (g : Nat → Word) (sp script src dst : Word) (found n : Nat) (t : State) :
    Prop where
  /-- The call. -/
  call : Calling sp t.regs t.mem (HeapService.move).base (delete + 592) t
  /-- A2: the count. -/
  zero : t.regs 12 = 0
  /-- The registers. -/
  waits : TailWaits g t.regs sp script src found n
  /-- S4: the destination. -/
  place : t.regs 20 = dst

/-- The rest is appended to an inline result. -/
theorem tailInline (linked : Linked p m)
    (waits : TailWaits g r sp script src found n) (field : r 22 = word size)
    (some : 0 < found) (few : found < 2 ^ 31) (short : size ≤ 28) (many : n < 2 ^ 29) :
    CheckedArrives p ⟨delete + 536, r, m⟩ (fun t =>
      size + n ≤ 28 ∧ TailCall g sp script src (sp + 72#64 + word size) found n t ∧ t.mem = m ∨
      28 < size + n ∧
        Calling sp t.regs t.mem (HeapService.malloc).base (delete + 1010) t ∧
        TailWaits g t.regs sp script src found n ∧ t.regs 22 = word size ∧
        t.regs 21 = word (slack (size + n)) ∧ t.regs 10 = word (slack (size + n)) ∧
        t.mem = m) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨top, r8, r9, r18, r19, r23, r24, gp, tp⟩ := waits
  have match_ : (word found == 0#64) = false := by
    rw [show 0#64 = word 0 from rfl, Counts.same (by omega) (by decide)]
    simpa using some.ne'
  have value0 := Counts.value (n := size) (by omega)
  have value := Counts.value (n := size + n) (by omega)
  have sign := Counts.signed (n := size + n) (by omega)
  have sum : word size + word n = word (size + n) := Counts.add ..
  have half := half_word (n := size + n) (by omega)
  have sum2 : word ((size + n) / 2) + word (size + n) = word (slack (size + n)) := Counts.add ..
  have large : 28 < size + n → ¬ slack (size + n) ≤ 28 := by unfold slack; omega
  have value2 := Counts.value (n := slack (size + n)) (by unfold slack; omega)
  have sign3 := Counts.signed (n := slack (size + n)) (by unfold slack; omega)
  rv_steps 3 linked ex room [top, r19, r18, field, match_, value0, short, Nat.not_lt.mpr short,
    sum, sign, value]
  by_cases big : 28 < size + n
  · simp only [decide_eq_true big, ↓reduceIte]
    rv_walk linked ex room [top, half, sum2, large big, value2, sign3,
      shifts (n := slack (size + n)) (by unfold slack; omega)]
    refine ⟨_, .refl, .inr ⟨big, ⟨?_, rfl, rfl, top, fun _ _ => rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
    · dsimp only; decide
    all_goals simp [put_apply, *]
  · simp only [decide_eq_false big, Bool.false_eq_true, ↓reduceIte]
    rv_walk linked ex room [top, field, shifts (n := size) (by omega), BitVec.add_right_neg]
    refine ⟨_, .refl, .inl ⟨by omega, ⟨⟨?_, rfl, rfl, top, fun _ _ => rfl⟩, ?_, ⟨?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, rfl⟩⟩
    · dsimp only; decide
    all_goals simp [put_apply, *]

/-- The rest is appended to a result in a block. -/
theorem tailBlock (linked : Linked p m) (room : Room p 4096 224 0 sp)
    (waits : TailWaits g r sp script src found n) (field : r 22 = word (size + 29))
    (some : 0 < found) (few : found < 2 ^ 31)
    (ptr : readLE m (sp + 72#64) 8 = data) (limit : readLE m (sp + 80#64) 4 = word cap)
    (small : cap < 2 ^ 31) (less : size < 2 ^ 29) (many : n < 2 ^ 29) (large : 28 < cap) :
    CheckedArrives p ⟨delete + 536, r, m⟩ (fun t =>
      size + n ≤ cap ∧ TailCall g sp script src (data + word size) found n t ∧ t.mem = m ∨
      cap < size + n ∧
        Calling sp t.regs t.mem (HeapService.realloc).base (delete + 874) t ∧
        TailWaits g t.regs sp script src found n ∧ t.regs 22 = word (slack (size + n)) ∧
        t.regs 21 = word size ∧ t.regs 10 = data ∧ t.regs 11 = word (slack (size + n)) ∧
        t.mem = m) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨top, r8, r9, r18, r19, r23, r24, gp, tp⟩ := waits
  have match_ : (word found == 0#64) = false := by
    rw [show 0#64 = word 0 from rfl, Counts.same (by omega) (by decide)]
    simpa using some.ne'
  have minus : word (size + 29) + 18446744073709551587#64 = word size := by
    rw [← Counts.add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have value0 := Counts.value (n := size + 29) (by omega)
  have signs := Counts.signed (n := size) (by omega)
  have signc := Counts.signed (n := cap) (by omega)
  have value := Counts.value (n := size + n) (by omega)
  have value1 := Counts.value (n := cap) (by omega)
  have sign2 := Counts.signed (n := size + n) (by omega)
  have sum : word size + word n = word (size + n) := Counts.add ..
  have half := half_word (n := size + n) (by omega)
  have sum2 : word ((size + n) / 2) + word (size + n) = word (slack (size + n)) := Counts.add ..
  have large2 : cap < size + n → ¬ slack (size + n) ≤ 28 := by unfold slack; omega
  have value2 := Counts.value (n := slack (size + n)) (by unfold slack; omega)
  have sign3 := Counts.signed (n := slack (size + n)) (by unfold slack; omega)
  rv_steps 3 linked ex room [top, r19, r18, field, match_, value0, (by omega : 28 < size + 29),
    ptr, limit, minus, signs, signc, sum, sign2, value, value1]
  by_cases big : cap < size + n
  · simp only [decide_eq_true big, ↓reduceIte]
    rv_walk linked ex room [top, half, sum2, large2 big, value2, sign3,
      shifts (n := slack (size + n)) (by unfold slack; omega)]
    refine ⟨_, .refl, .inr ⟨big, ⟨?_, rfl, rfl, top, fun _ _ => rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
    · dsimp only; decide
    all_goals simp [put_apply, *]
  · simp only [decide_eq_false big, Bool.false_eq_true, ↓reduceIte]
    rv_walk linked ex room [top]
    refine ⟨_, .refl, .inl ⟨by omega, ⟨⟨?_, rfl, rfl, top, fun _ _ => rfl⟩, ?_, ⟨?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, rfl⟩⟩
    · dsimp only; decide
    all_goals simp [put_apply, *]

/-- The inline bytes move to the new block. -/
theorem tailFirst (linked : Linked p m)
    (waits : TailWaits g r sp script src found n) (field : r 22 = word size)
    (some : r 10 = a) (nonzero : a ≠ 0) (short : size ≤ 28) :
    CheckedArrives p ⟨delete + 1010, r, m⟩ (fun t =>
      Calling sp t.regs t.mem (HeapService.copy).base (delete + 1034) t ∧
      TailWaits g t.regs sp script src found n ∧ t.regs 22 = word size ∧ t.regs 20 = a ∧
      t.regs 25 = word size ∧ t.regs 21 = r 21 ∧ t.regs 10 = a ∧ t.regs 11 = sp + 72#64 ∧
      t.regs 12 = word size ∧ t.mem = m) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨top, r8, r9, r18, r19, r23, r24, gp, tp⟩ := waits
  have live : (a == 0#64) = false := beq_eq_false_iff_ne.mpr nonzero
  rv_walk linked ex linked [top, some, live, field, shifts (n := size) (by omega)]
  refine ⟨_, .refl, ⟨?_, rfl, rfl, top, fun _ _ => rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · dsimp only; decide
  all_goals simp [put_apply, *]

/-- The new block is entered in the result, and the rest follows. -/
theorem tailMoved (linked : Linked p m) (room : Room p 4096 224 0 sp)
    (waits : TailWaits g r sp script src found n) (field : r 22 = word size)
    (block : r 20 = a) (length : r 25 = word size) (wants : r 21 = word cap) (short : size ≤ 28) :
    CheckedArrives p ⟨delete + 1034, r, m⟩ (fun t =>
      TailCall g sp script src (a + word size) found n t ∧
      t.mem = storeLE 4 (storeLE 4 (storeLE 8 m (sp + 72#64) a) (sp + 80#64) (word cap))
        (sp + 100#64) (word (size + 29))) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨top, r8, r9, r18, r19, r23, r24, gp, tp⟩ := waits
  have sign2 := Counts.signed (n := size + 29) (by omega)
  have sum : word size + 29#64 = word (size + 29) := Counts.add ..
  rv_walk linked ex room [top, block, wants, length, field, sum, sign2]
  refine ⟨_, .refl, ⟨⟨?_, rfl, rfl, top, fun _ _ => rfl⟩, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩, ?_⟩, ?_⟩
  · dsimp only; decide
  all_goals simp [put_apply, *]

/-- The larger block is entered in the result, and the rest follows. -/
theorem tailNext (linked : Linked p m) (room : Room p 4096 224 0 sp)
    (waits : TailWaits g r sp script src found n) (some : r 10 = a)
    (nonzero : a ≠ 0) (want : r 22 = word cap) (length : r 21 = word size) :
    CheckedArrives p ⟨delete + 874, r, m⟩ (fun t =>
      TailCall g sp script src (a + word size) found n t ∧
      t.mem = storeLE 4 (storeLE 8 m (sp + 72#64) a) (sp + 80#64) (word cap)) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨top, r8, r9, r18, r19, r23, r24, gp, tp⟩ := waits
  have live : (a == 0#64) = false := beq_eq_false_iff_ne.mpr nonzero
  rv_walk linked ex room [top, some, live, want, length]
  refine ⟨_, .refl, ⟨⟨?_, rfl, rfl, top, fun _ _ => rfl⟩, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩, ?_⟩, ?_⟩
  · dsimp only; decide
  all_goals simp [put_apply, *]

end BtcLean.Impl.ISA.RV64.CoreSpend
