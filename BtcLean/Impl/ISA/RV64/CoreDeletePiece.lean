import BtcLean.Impl.ISA.RV64.CoreDeleteAsk
import BtcLean.Impl.ISA.RV64.CoreHeapCall
import BtcLean.Impl.ISA.ScriptGrowth

/-!
  # Finding room for a kept opcode on RV64

  Before it copies an opcode, FindAndDelete makes room for it in the result.
  A result that is too small moves to a larger block.

  Checked claims:
  * With room left the code reaches the common copy at +156.
  * A full result leads to one request with the new capacity.
  * After the request the result has its new address and capacity.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)
open X86 (Slots Counts.low Counts.value Counts.signed Counts.add Counts.distance)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {g r : Nat → Word}
  {sp script pattern last src data a : Word} {cap size found n : Nat}

/-- The registers while a kept opcode waits. -/
structure PieceWaits (g r : Nat → Word) (sp script pattern last src : Word) (found n : Nat) :
    Prop where
  /-- The registers of the whole scan. -/
  live : DeleteLive g r sp script pattern last found
  /-- S0: the opcode. -/
  first : r 8 = src
  /-- S11: its end. -/
  cur : r 27 = src + word n

/-- The registers at the copy of an opcode of `n` bytes to `dst`. -/
structure PieceRegs (g r : Nat → Word) (sp script pattern last src dst : Word) (found n : Nat) :
    Prop where
  /-- The registers before. -/
  waits : PieceWaits g r sp script pattern last src found n
  /-- S1: the destination. -/
  place : r 9 = dst
  /-- S2: the length. -/
  many : r 18 = word n
  /-- S9: the same after a sign extension. -/
  count : r 25 = word n

/-- The empty shift that precedes the copy. -/
structure PieceCall (g : Nat → Word) (sp script pattern last src dst : Word) (found n : Nat)
    (t : State) : Prop where
  /-- The call. -/
  call : Calling sp t.regs t.mem (HeapService.move).base (delete + 164) t
  /-- A2: the count. -/
  zero : t.regs 12 = 0
  /-- The registers. -/
  regs : PieceRegs g t.regs sp script pattern last src dst found n

/-- The opcode is appended to an inline result. -/
theorem pieceInline (linked : Linked p m) (room : Room p 4096 224 0 sp)
    (waits : PieceWaits g r sp script pattern last src found n) (field : r 22 = word size)
    (iter : readLE m (sp + 64#64) 8 = src + word n) (args : Slots m sp (deleteArgs sp))
    (short : size ≤ 28) (many : n < 2 ^ 29) :
    CheckedArrives p ⟨delete + 114, r, m⟩ (fun t =>
      size + n ≤ 28 ∧ PieceCall g sp script pattern last src (sp + 72#64 + word size) found n t ∧
        t.mem = m ∨
      28 < size + n ∧
        Calling sp t.regs t.mem (HeapService.malloc).base (delete + 490) t ∧
        PieceWaits g t.regs sp script pattern last src found n ∧ t.regs 22 = word size ∧
        t.regs 18 = word n ∧ t.regs 25 = word n ∧ t.regs 10 = word (slack (size + n)) ∧
        t.mem = storeLE 4 m (sp + 16#64) (word (slack (size + n)))) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have arg : readLE m (sp + 8#64) 8 = sp + 72#64 := args (8, sp + 72#64) (by simp [deleteArgs])
  obtain ⟨⟨top, r19, r20, r21, r23, r24, r26, gp, tp⟩, r8, r27⟩ := waits
  have value := Counts.value (n := n + size) (by omega)
  have sign := Counts.signed (n := n) (by omega)
  have sign2 := Counts.signed (n := n + size) (by omega)
  have sum : word n + word size = word (n + size) := Counts.add ..
  have half := half_word (n := n + size) (by omega)
  have sum2 : word (n + size) + word ((n + size) / 2) = word (slack (size + n)) := by
    rw [Counts.add, slack]
    congr 1
    omega
  have large : 28 < n + size → ¬ slack (size + n) ≤ 28 := by unfold slack; omega
  have low := Counts.low (n := slack (size + n)) (by unfold slack; omega)
  have value2 := Counts.value (n := slack (size + n)) (by unfold slack; omega)
  have sign3 := Counts.signed (n := slack (size + n)) (by unfold slack; omega)
  rv_steps 1 linked ex room [top, iter, r8, r27, r20, field, Counts.distance, sign, sum, sign2,
    value]
  by_cases big : 28 < n + size
  · simp only [big, decide_true, ↓reduceIte]
    rv_walk linked ex room [top, r20, half, sum2, large big, value2, low, sign3,
      shifts (n := slack (size + n)) (by unfold slack; omega)]
    refine ⟨_, .refl, .inr ⟨by omega, ⟨?_, rfl, rfl, top, fun _ _ => rfl⟩, ⟨⟨?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
    · dsimp only; decide
    all_goals simp [put_apply, *]
  · simp only [big, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex room [top, r8, r27, r20, field, arg, shifts (n := size) (by omega)]
    refine ⟨_, .refl, .inl ⟨by omega, ⟨⟨?_, rfl, rfl, top, fun _ _ => rfl⟩, rfl, ⟨⟨⟨?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩⟩, rfl⟩⟩
    · dsimp only; decide
    all_goals simp [put_apply, *]

/-- The opcode is appended to a result in a block. -/
theorem pieceBlock (linked : Linked p m) (room : Room p 4096 224 0 sp)
    (waits : PieceWaits g r sp script pattern last src found n) (field : r 22 = word (size + 29))
    (ptr : readLE m (sp + 72#64) 8 = data) (limit : readLE m (sp + 80#64) 4 = word cap)
    (large : 28 < cap) (small : cap < 2 ^ 31) (few : size < 2 ^ 29) (many : n < 2 ^ 29) :
    CheckedArrives p ⟨delete + 316, r, m⟩ (fun t =>
      size + n ≤ cap ∧ PieceCall g sp script pattern last src (data + word size) found n t ∧
        t.mem = m ∨
      cap < size + n ∧
        Calling sp t.regs t.mem (HeapService.realloc).base (delete + 432) t ∧
        PieceWaits g t.regs sp script pattern last src found n ∧ t.regs 22 = word (size + 29) ∧
        t.regs 9 = word (slack (size + n)) ∧ t.regs 18 = word n ∧ t.regs 25 = word n ∧
        t.regs 10 = data ∧ t.regs 11 = word (slack (size + n)) ∧
        t.mem = storeLE 8 m (sp + 16#64) (word size)) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨⟨top, r19, r20, r21, r23, r24, r26, gp, tp⟩, r8, r27⟩ := waits
  have less : word (size + 29) + 18446744073709551587#64 = word size := by
    rw [← Counts.add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have signs := Counts.signed (n := size) (by omega)
  have signc := Counts.signed (n := cap) (by omega)
  have value := Counts.value (n := size + n) (by omega)
  have value1 := Counts.value (n := cap) (by omega)
  have sign := Counts.signed (n := n) (by omega)
  have sign2 := Counts.signed (n := size + n) (by omega)
  have sum : word size + word n = word (size + n) := Counts.add ..
  have half := half_word (n := size + n) (by omega)
  have sum2 : word ((size + n) / 2) + word (size + n) = word (slack (size + n)) := Counts.add ..
  have large2 : cap < size + n → ¬ slack (size + n) ≤ 28 := by unfold slack; omega
  have value2 := Counts.value (n := slack (size + n)) (by unfold slack; omega)
  have sign3 := Counts.signed (n := slack (size + n)) (by unfold slack; omega)
  rv_steps 1 linked ex room [top, ptr, limit, r8, r27, r20, field, less, Counts.distance, sign,
    signs, signc, sum, sign2, value, value1]
  by_cases big : cap < size + n
  · simp only [decide_eq_true big, ↓reduceIte]
    rv_walk linked ex room [top, r20, half, sum2, large2 big, value2, sign3,
      shifts (n := slack (size + n)) (by unfold slack; omega)]
    refine ⟨_, .refl, .inr ⟨by omega, ⟨?_, rfl, rfl, top, fun _ _ => rfl⟩, ⟨⟨?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · dsimp only; decide
    all_goals simp [put_apply, *]
  · simp only [decide_eq_false big, Bool.false_eq_true, ↓reduceIte]
    rv_walk linked ex room [top, r8, r27, r20, field]
    refine ⟨_, .refl, .inl ⟨by omega, ⟨⟨?_, rfl, rfl, top, fun _ _ => rfl⟩, rfl, ⟨⟨⟨?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩⟩, rfl⟩⟩
    · dsimp only; decide
    all_goals simp [put_apply, *]

/-- The inline bytes move to the new block. -/
theorem pieceFirst (linked : Linked p m) (room : Room p 4096 224 0 sp)
    (waits : PieceWaits g r sp script pattern last src found n) (field : r 22 = word size)
    (some : r 10 = a) (nonzero : a ≠ 0) (wants : readLE m (sp + 16#64) 4 = word cap)
    (short : size ≤ 28) (small : cap < 2 ^ 30) :
    CheckedArrives p ⟨delete + 490, r, m⟩ (fun t =>
      Calling sp t.regs t.mem (HeapService.copy).base (delete + 518) t ∧
      PieceWaits g t.regs sp script pattern last src found n ∧ t.regs 22 = word size ∧
      t.regs 9 = a ∧ t.regs 18 = r 18 ∧ t.regs 25 = r 25 ∧ t.regs 10 = a ∧
      t.regs 11 = sp + 72#64 ∧ t.regs 12 = word size ∧
      t.mem = storeLE 8 (storeLE 4 m (sp + 24#64) (word cap)) (sp + 16#64) (word size)) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨⟨top, r19, r20, r21, r23, r24, r26, gp, tp⟩, r8, r27⟩ := waits
  have live : (a == 0#64) = false := beq_eq_false_iff_ne.mpr nonzero
  have sign := Counts.signed (n := cap) (by omega)
  rv_walk linked ex room [top, some, live, wants, sign, field, shifts (n := size) (by omega)]
  refine ⟨_, .refl, ⟨?_, rfl, rfl, top, fun _ _ => rfl⟩, ⟨⟨?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; decide
  all_goals simp [put_apply, *]

/-- The new block is entered in the result, and the opcode follows. -/
theorem pieceMoved (linked : Linked p m) (room : Room p 4096 224 0 sp)
    (waits : PieceWaits g r sp script pattern last src found n) (field : r 22 = word size)
    (block : r 9 = a) (many : r 18 = word n) (count : r 25 = word n)
    (wants : readLE m (sp + 24#64) 4 = word cap) (length : readLE m (sp + 16#64) 8 = word size)
    (short : size ≤ 28) (small : cap < 2 ^ 30) :
    CheckedArrives p ⟨delete + 518, r, m⟩ (fun t =>
      PieceCall g sp script pattern last src (a + word size) found n t ∧
      t.mem = storeLE 4 (storeLE 4 (storeLE 8 m (sp + 72#64) a) (sp + 80#64) (word cap))
        (sp + 100#64) (word (size + 29))) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨⟨top, r19, r20, r21, r23, r24, r26, gp, tp⟩, r8, r27⟩ := waits
  have sign := Counts.signed (n := cap) (by omega)
  have sign2 := Counts.signed (n := size + 29) (by omega)
  have sum : word size + 29#64 = word (size + 29) := Counts.add ..
  rv_walk linked ex room [top, block, wants, length, field, sign, sum, sign2]
  refine ⟨_, .refl, ⟨⟨?_, rfl, rfl, top, fun _ _ => rfl⟩, rfl, ⟨⟨⟨?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩⟩, ?_⟩
  · dsimp only; decide
  all_goals simp [put_apply, *]

/-- The larger block is entered in the result, and the opcode follows. -/
theorem pieceNext (linked : Linked p m) (room : Room p 4096 224 0 sp)
    (waits : PieceWaits g r sp script pattern last src found n) (some : r 10 = a)
    (nonzero : a ≠ 0) (want : r 9 = word cap) (many : r 18 = word n) (count : r 25 = word n)
    (length : readLE m (sp + 16#64) 8 = word size) :
    CheckedArrives p ⟨delete + 432, r, m⟩ (fun t =>
      PieceCall g sp script pattern last src (a + word size) found n t ∧
      t.mem = storeLE 4 (storeLE 8 m (sp + 72#64) a) (sp + 80#64) (word cap)) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨⟨top, r19, r20, r21, r23, r24, r26, gp, tp⟩, r8, r27⟩ := waits
  have live : (a == 0#64) = false := beq_eq_false_iff_ne.mpr nonzero
  rv_walk linked ex room [top, some, live, want, length]
  refine ⟨_, .refl, ⟨⟨?_, rfl, rfl, top, fun _ _ => rfl⟩, rfl, ⟨⟨⟨?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩⟩, ?_⟩
  · dsimp only; decide
  all_goals simp [put_apply, *]

end BtcLean.Impl.ISA.RV64.CoreSpend
