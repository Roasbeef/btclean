import BtcLean.Impl.ISA.HeapScriptTake
import BtcLean.Impl.ISA.RV64.CoreRowNow
import BtcLean.Impl.ISA.RV64.CoreTapscriptCopyCode
import BtcLean.Impl.ISA.Spend.WitnessSize

/-!
  # RV64 VerifyWitnessProgram adds up the size of the witness

  The copy of the tapscript first moves into the script object at offset 152.
  Core then computes the budget of the tapscript. It starts with the size of
  the prefix for the number of items. For each item it adds the size of the
  length prefix and the length.

  Checked claims:
  * The script object gets all 32 bytes of the temporary one.
  * The loop adds the size of every item with its length prefix.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Spend (prefixSize rowsSize rowsSize_cons)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (keepRegs joinRegs headRegs)
open CoreSpend hiding Linked
open CoreWitness
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {C : ProgramCall} {r : Nat → Word}
  {vec src cur stop a : Word} {c n l i left acc : Nat} {rows : List StackRow}

/-- The registers of the loop besides those that stay: the end of the headers
and three limits. -/
def _root_.BtcLean.Impl.ISA.RV64.CoreWitness.ProgramCall.weighing (C : ProgramCall)
    (vec src : Word) (c : Nat) (stop : Word) : List (Nat × Word) :=
  C.running vec src c ++ [(10, stop), (11, 4294967295#64), (28, 252), (6, 65536)]

/-- They are known one by one. -/
private theorem weighRegs (h : Regs (C.weighing vec src c stop) r) :
    r 10 = stop ∧ r 11 = 4294967295#64 ∧ r 28 = 252#64 ∧ r 6 = 65536#64 := by
  refine ⟨h (10, _) ?_, h (11, _) ?_, h (28, _) ?_, h (6, _) ?_⟩ <;>
    simp [ProgramCall.weighing]

/-- Show that a step keeps the registers of the loop. -/
local macro "weigh_kept" : tactic => `(tactic| simp [ProgramCall.weighing, ProgramCall.running,
  ProgramCall.live, put_apply])

/-- A four-byte store ignores a sign extension. -/
private theorem store_signed (m : Memory) (a v : Word) :
    storeLE 4 m a ((v.truncate 32).signExtend 64) = storeLE 4 m a v := by
  funext x
  simp only [storeLE]
  split
  · rename_i lt
    have cases4 : (x - a).toNat = 0 ∨ (x - a).toNat = 1 ∨ (x - a).toNat = 2 ∨
        (x - a).toNat = 3 := by omega
    rcases cases4 with h | h | h | h <;> rw [h] <;> bv_decide
  · rfl

/-- The three words and the two sizes are the whole object. -/
private theorem objectTaken {sp : Word} : ∃ done, Taken m (storeLE 4 (storeLE 8 (storeLE 4
    (storeLE 8 (storeLE 8 m (sp + 152#64) (readLE m (sp + 344#64) 8)) (sp + 160#64)
      (readLE m (sp + 352#64) 8)) (sp + 180#64)
        (((readLE m (sp + 372#64) 4).truncate 32).signExtend 64)) (sp + 168#64)
          (readLE m (sp + 360#64) 8)) (sp + 176#64)
            (((readLE m (sp + 368#64) 4).truncate 32).signExtend 64)) (sp + 152#64) (sp + 344#64)
              32 done ∧ ∀ j < 32, done j := by
  have step {mid : Memory} {done : Nat → Prop} (o w : Nat) (small : w ≤ 8) (fit : o + w ≤ 32)
      (h : Taken m mid (sp + 152#64) (sp + 344#64) 32 done) := h.move small fit (by decide)
  have c1 := step (mid := m) 0 8 (by decide) (by decide) .start
  have c2 := step 8 8 (by decide) (by decide) c1
  have c3 := step 28 4 (by decide) (by decide) c2
  have c4 := step 16 8 (by decide) (by decide) c3
  have c5 := step 24 4 (by decide) (by decide) c4
  have found : ∃ done, Taken m _ (sp + 152#64) (sp + 344#64) 32 done ∧ ∀ j < 32, done j :=
    ⟨_, c5, fun j lt => by omega⟩
  simp only [word, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at found
  rw [store_signed, store_signed]
  exact found

/-- The copy moves into the script object, and the loop over the `n` items
starts. -/
theorem weightStart (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.running vec src c) r) (inline : readLE m (C.sp + 180#64) 4 = 0)
    (read : Span p.readable vec 16) (even : vec.toNat % 8 = 0) (away : Far C.sp vec 16)
    (first : readLE m vec 8 = src) (last : readLE m (vec + 8#64) 8 = src + word (24 * n))
    (few : n ≤ 4000000) :
    CheckedArrives p ⟨programEntry + 1634, r, m⟩ fun t =>
      t.pc = programEntry + 1722 ∧
      Regs (C.weighing vec src c (src + word (24 * n))) t.regs ∧ t.regs 14 = src ∧
      t.regs 15 = word (prefixSize n) ∧ Changes (spots C.sp [(152#64, 32)]) m t.mem ∧
      ∃ done, Taken m t.mem (C.sp + 152#64) (C.sp + 344#64) 32 done ∧ ∀ j < 32, done j := by
  obtain ⟨r2, -, -, -, -, r9⟩ := runningRegs hold
  have v0 := first_access read even 8 (by decide) (by decide)
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have g0 : Far C.sp vec 8 := fun i lt => away i (by omega)
  have g8 := away.field 8 8 (by decide)
  have value : (word (24 * n)).toNat = 24 * n := X86.Counts.value (by omega)
  refine enterPiece .leaf 92 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  have none : decide (28 < (BitVec.signExtend 64 (BitVec.truncate 32 (0#64 : Word))).toNat) =
      false := by decide
  rv_steps 1 code ex room [r2, inline, none]
  rv_steps 6 code ex room [r2, r9, first, last, X86.StackReads.foreign g0,
    X86.StackReads.foreign g8, X86.Counts.distance, value]
  by_cases one : n ≤ 252
  · simp only [show 24 * n ≤ 6048 by omega, decide_true, ↓reduceIte]
    rv_steps 2 code ex linked [] 180
    refine ⟨_, .refl, by dsimp only; decide, joinRegs (keepRegs hold (by weigh_kept)) ?_, rfl, ?_,
      by rv_spots, objectTaken⟩
    · simp [Regs, put_apply]
    · simp [put_apply, prefixSize, one, word]
  · simp only [show ¬24 * n ≤ 6048 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases three : n ≤ 65535
    · rv_steps 1 code ex linked [value, show 24 * n ≤ 1572840 by omega, decide_true, ↓reduceIte]
      rv_steps 2 code ex linked [] 180
      refine ⟨_, .refl, by dsimp only; decide, joinRegs (keepRegs hold (by weigh_kept)) ?_, rfl,
        ?_, by rv_spots, objectTaken⟩
      · simp [Regs, put_apply]
      · simp [put_apply, prefixSize, one, three, word]
    · rv_steps 1 code ex linked [value, show ¬24 * n ≤ 1572840 by omega, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      rv_steps 1 code ex linked [value, show (3#64 <<< 35 + 18446744073709551592#64 : Word).toNat =
        103079215080 by decide, show ¬103079215080 < 24 * n by omega, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      rv_steps 1 code ex linked [] 180
      refine ⟨_, .refl, by dsimp only; decide, joinRegs (keepRegs hold (by weigh_kept)) ?_, rfl,
        ?_, by rv_spots, objectTaken⟩
      · simp [Regs, put_apply]
      · simp [put_apply, prefixSize, one, three, word]

/-- One item is added. -/
private theorem weightRow (linked : Linked p m) (hold : Regs (C.weighing vec src c stop) r)
    (at_ : r 14 = cur) (more : stop ≠ cur) (read : Span p.readable cur 24)
    (even : cur.toNat % 8 = 0) (first : readLE m cur 8 = a)
    (last : readLE m (cur + 8#64) 8 = a + word l) (small : l ≤ 4000000) (sum : r 15 = word acc) :
    CheckedArrives p ⟨programEntry + 1722, r, m⟩ fun t =>
      t.pc = programEntry + 1722 ∧ Regs (C.weighing vec src c stop) t.regs ∧
      t.regs 14 = cur + 24#64 ∧ t.regs 15 = word (acc + (prefixSize l + l)) ∧ t.mem = m := by
  obtain ⟨r10, r11, r28, r6⟩ := weighRegs hold
  have v0 := first_access read even 8 (by decide) (by decide)
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have test : (stop == cur) = false := beq_eq_false_iff_ne.mpr more
  have value := X86.Counts.value (n := l) (by omega)
  -- Both sizes of the prefix are added by the same code.
  have tail {g : Nat → Word} (regs : Regs (C.weighing vec src c stop) g) (g14 : g 14 = cur)
      (g12 : g 12 = word (prefixSize l)) (g13 : g 13 = word l) (g16 : g 16 = a + word l)
      (g17 : g 17 = a) (g15 : g 15 = word acc) :
      CheckedArrives p ⟨programEntry + 1754, g, m⟩ fun t =>
        t.pc = programEntry + 1722 ∧ Regs (C.weighing vec src c stop) t.regs ∧
        t.regs 14 = cur + 24#64 ∧ t.regs 15 = word (acc + (prefixSize l + l)) ∧ t.mem = m := by
    refine enterPiece .leaf 212 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    by_cases zero : l = 0
    · subst zero
      have same : a + word 0 = a := BitVec.add_zero a
      rv_steps 1 code ex linked [g12, g15, g16, g17, same, beq_self_eq_true, ↓reduceIte]
      rv_steps 1 code ex linked [g14] 180
      exact ⟨_, .refl, by dsimp only; decide, keepRegs regs (by weigh_kept), rfl,
        X86.Counts.add acc _, rfl⟩
    · have differ : (a == a + word l) = false :=
        Bool.beq_comm.trans (X86.Counts.differ a (by omega) (by omega))
      rv_steps 1 code ex linked [g12, g15, g16, g17, differ, Bool.false_eq_true, ↓reduceIte]
      rv_steps 1 code ex linked [g13, g14] 180
      refine ⟨_, .refl, by dsimp only; decide, keepRegs regs (by weigh_kept), rfl, ?_, rfl⟩
      simp [put_apply, X86.Counts.add]
  refine enterPiece .leaf 180 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r10, at_, test, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex linked [at_, first, last, X86.Counts.distance, r28, value]
  by_cases short : l ≤ 252
  · simp only [short, decide_true, ↓reduceIte]
    rv_steps 1 code ex linked []
    refine tail (keepRegs hold (by weigh_kept)) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [put_apply, at_, sum, prefixSize, short, word]
  · simp only [short, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases medium : l ≤ 65535
    · rv_steps 1 code ex linked [r6, value, show l < 65536 by omega, decide_true, ↓reduceIte]
      rv_steps 1 code ex linked []
      refine tail (keepRegs hold (by weigh_kept)) ?_ ?_ ?_ ?_ ?_ ?_
      all_goals simp [put_apply, at_, sum, prefixSize, short, medium, word]
    · rv_steps 1 code ex linked [r6, value, show ¬l < 65536 by omega, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      rv_steps 1 code ex linked [r11, value, show (4294967295#64 : Word).toNat = 4294967295 by
        decide, show ¬4294967295 < l by omega, decide_false, Bool.false_eq_true, ↓reduceIte] 212
      rv_steps 1 code ex linked [] 212
      refine tail (keepRegs hold (by weigh_kept)) ?_ ?_ ?_ ?_ ?_ ?_
      all_goals simp [put_apply, at_, sum, prefixSize, short, medium, word]

/-- The items from the present one on are added. -/
theorem weightRows (linked : Linked p m)
    (hold : Regs (C.weighing vec src c (src + word (24 * rows.length))) r)
    (at_ : r 14 = src + word (24 * i)) (few : rows.length ≤ 4000000)
    (items : ∀ i (lt : i < rows.length), RowNow p.readable m (src + word (24 * i)) rows[i])
    (count : i + left = rows.length) (sum : r 15 = word acc) :
    CheckedArrives p ⟨programEntry + 1722, r, m⟩ fun t =>
      t.pc = programEntry + 1774 ∧ Regs (C.running vec src c) t.regs ∧
      t.regs 15 = word (acc + rowsSize (rows.drop i)) ∧ t.mem = m := by
  induction left generalizing i r acc with
  | zero =>
    obtain rfl : i = rows.length := by omega
    have r10 := (weighRegs hold).1
    refine enterPiece .leaf 180 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 1 code ex linked [r10, at_, beq_self_eq_true, ↓reduceIte]
    refine ⟨_, .refl, by dsimp only; decide, headRegs hold, ?_, rfl⟩
    simpa [rowsSize] using sum
  | succ left hyp =>
    have item := items i (by omega)
    have more : src + word (24 * rows.length) ≠ src + word (24 * i) := by
      rw [ne_eq, BitVec.add_right_inj, ← BitVec.toNat_inj, X86.Counts.value (by omega),
        X86.Counts.value (by omega)]
      omega
    obtain ⟨t, path, pc, regs, r14, r15, same⟩ := weightRow linked hold at_ more item.read
      item.even item.first item.last item.small sum
    obtain ⟨pcT, rT, mT⟩ := t
    dsimp only at *
    subst pc same
    obtain ⟨v, path', pc', regs', r15', same'⟩ := hyp (r := rT) (i := i + 1) regs
      (r14.trans (by rw [BitVec.add_assoc, show (24#64 : Word) = word 24 from rfl, X86.Counts.add,
        Nat.mul_add_one])) (by omega) r15
    refine ⟨v, path.trans path', pc', regs', ?_, same'⟩
    rw [r15', List.drop_eq_getElem_cons (by omega : i < rows.length), rowsSize_cons, Nat.add_assoc]

end BtcLean.Impl.ISA.RV64.CoreTaproot
