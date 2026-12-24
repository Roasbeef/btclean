import BtcLean.Impl.ISA.RV64.ExecuteSigningActive
import BtcLean.Impl.ISA.RV64.ExecuteSigningOmitRow
import BtcLean.Impl.ISA.RV64.ExecuteSigningTest
import BtcLean.Impl.ISA.RV64.LegacyCopy

/-!
  # The three edit loops of RV64 calcSignatureHash

  Each loop walks one array of records through its table of pointers. The
  first loop replaces the scripts of the inputs. The second loop blanks the
  outputs before the signed index. The third loop clears the sequences of the
  other inputs. The number of records is arbitrary.

  Checked claims:
  * Each loop ends in the memory of its pass over the records.
  * It keeps the stack pointer, the goroutine and the signed index.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend (rowAt pass)

variable {p : Permissions} {c : Copy} {m : Memory} {i j : Nat} {ptr len cap g : Word} {s : State}

/-- A counter below the number of records moves to the next record. -/
theorem word_next : word j + 1 = word (j + 1) := by
  rw [word, word, BitVec.ofNat_add]
  rfl

/-- A counter selects an eight-byte table entry. -/
theorem word_slot : word j <<< 3 = word (8 * j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- A small counter keeps its value. -/
theorem word_small (lt : j < 2 ^ 64) : (word j).toNat = j := Nat.mod_eq_of_lt lt

/-- Equal small counters denote the same index. -/
theorem word_eq (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) : word j = word i ↔ j = i :=
  ⟨fun h => by rw [← word_small hi, ← word_small hj, h], fun h => by rw [h]⟩

/-- The number of inputs is small. -/
theorem Place.inputs (at_ : Place p c) : c.numIn < 2 ^ 58 := by
  have := at_.inRow.1
  omega

/-- The number of outputs is small. -/
theorem Place.outputs (at_ : Place p c) : c.numOut < 2 ^ 60 := by
  have := at_.outRow.1
  omega

/-- The input arrays do not wrap. -/
theorem Place.fitsIn (at_ : Place p c) : 96 * c.numIn ≤ 2 ^ 64 := by
  have := at_.inRow.1
  omega

/-- The output arrays do not wrap. -/
theorem Place.fitsOut (at_ : Place p c) : 32 * c.numOut ≤ 2 ^ 64 := by
  have := at_.outRow.1
  omega

/-- The entry of a table that a counter selects. -/
theorem slot_access {t : Word} {n : Nat} (table : Span p.readable t (8 * n))
    (even : t.toNat % 8 = 0) (lt : j < n) : DataAccess p.readable (t + word (8 * j)) 8 := by
  refine ⟨?_, table.field (8 * j) 8 (by omega)⟩
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- What every step on an input record needs. -/
private theorem input_facts (at_ : Place p c) (fixed : Fixed c m) (hj : j < c.numIn) :
    DataAccess p.readable (c.ins + word (8 * j)) 8 ∧
    readLE m (c.ins + word (8 * j)) 8 = c.input j ∧
    DisjointRead (c.input j) 96 btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size ∧
    Span p.writable (c.input j) 96 ∧ (c.input j).toNat % 8 = 0 ∧
    DisjointRead (c.input j) 96 btcdRV64Barrier 4 :=
  ⟨slot_access at_.ins at_.insAligned hj, fixed.ins j hj,
    row_clear (at_.codeAway (c.inRow, 96 * c.numIn) (by simp [Copy.writes, Copy.rows])) hj,
    row_span at_.inRow hj,
    row_aligned at_.inAligned (by decide),
    row_clear (at_.barrierAway (c.inRow, 96 * c.numIn) (by simp [Copy.writes, Copy.rows])) hj⟩

/-- The state of the first loop before the record j. -/
structure ScriptsAt (c : Copy) (m : Memory) (i : Nat) (ptr len cap g : Word) (j : Nat)
    (s : State) : Prop where
  /-- Execution is at the loop test. -/
  pc : s.pc = btcdRV64CalcSignatureHashBase + 242
  /-- The stack pointer. -/
  stack : s.regs 2 = c.sp
  /-- The goroutine. -/
  thread : s.regs 27 = g
  /-- The number of inputs. -/
  count : s.regs 5 = word c.numIn
  /-- The length, pointer and capacity of the script. -/
  script : s.regs 6 = len ∧ s.regs 7 = ptr ∧ s.regs 8 = cap
  /-- The signed index. -/
  index : s.regs 9 = word i
  /-- The counter. -/
  cursor : s.regs 10 = word j
  /-- The visited records are edited. -/
  mem : s.mem = pass (scriptEdit c i ptr len cap) m j

/-- The first loop replaces the script of every input. -/
theorem ScriptsAt.run (start : ScriptsAt c m i ptr len cap g 0 s) (at_ : Place p c)
    (fixed : Fixed c m) (small : i < 2 ^ 64) (table : readLE m (c.sp + 80) 8 = c.ins)
    (count : readLE m (c.sp + 88) 8 = word c.numIn) :
    CheckedArrives p s (fun t => t.pc = btcdRV64CalcSignatureHashBase + 360 ∧ t.regs 2 = c.sp ∧
      t.regs 27 = g ∧ t.regs 9 = word i ∧
      t.mem = pass (scriptEdit c i ptr len cap) m c.numIn) := by
  have bound := at_.inputs
  have edits := scriptEdit_local (c := c) (i := i) (ptr := ptr) (len := len) (cap := cap)
  obtain ⟨t, path, last⟩ := Core.Copy.run (n := c.numIn) (rel := CheckedStep p)
    (ScriptsAt c m i ptr len cap g) s start fun j hj u h => by
      have writes : Changes c.rows m u.mem := by
        rw [h.mem]
        exact Copy.writes_in (edits.array at_.fitsIn hj.le)
      have live := fixed.after at_ (Copy.writes_rows writes)
      have number := (at_.word writes 88 8 (by decide)).trans count
      have base := (at_.word writes 80 8 (by decide)).trans table
      obtain ⟨access, slot, code, write, align, flag⟩ := input_facts at_ live hj
      have width : (word c.numIn).toNat = c.numIn := word_small (by omega)
      have cursor : (word j).toNat = j := word_small (by omega)
      obtain ⟨v, test, vpc, vr, vm⟩ := signingActive (r := u.regs) live.code at_.text (by
        rw [h.cursor, h.count, word_signed (by omega), word_signed (by omega)]
        exact_mod_cast hj)
      rw [h.cursor, h.index] at vpc
      rw [← h.pc] at test
      by_cases same : j = i
      · subst same
        rw [ite_eq_left rfl] at vpc
        obtain ⟨w, step, pc, sp, x27, x5, x6, x7, x8, x9, x10, mem⟩ :=
          signingSelectRow (r := u.regs) (row := c.input j) (slot := c.ins + word (8 * j)) live.code
            at_.text h.stack at_.read at_.aligned
            (by rw [h.index, cursor, show readLE u.mem (c.sp + 88) 8 = _ from number, width]
                exact hj)
            (by rw [h.index, word_slot]
                exact congrArg (· + word (8 * j)) base)
            access slot code write align at_.barrier live.barrier flag
        rw [← vpc, ← vr, ← vm] at step
        exact ⟨w, test.trans step, pc, sp, x27.trans h.thread, x5.trans h.count,
          ⟨x6.trans h.script.1, x7.trans h.script.2.1, x8.trans h.script.2.2⟩, x9.trans h.index,
          by rw [x10, h.cursor, word_next],
          by rw [mem, h.script.1, h.script.2.1, h.script.2.2, h.mem, pass, scriptEdit,
            ite_eq_left rfl]⟩
      have other : ¬word j = word i := fun eq => same ((word_eq small (by omega)).mp eq)
      rw [ite_eq_right other] at vpc
      obtain ⟨w, step, pc, sp, x27, x5, x6, x7, x8, x9, x10, mem⟩ :=
        signingOmitRow (r := u.regs) (row := c.input j) (slot := c.ins + word (8 * j)) live.code
          at_.text h.stack at_.read at_.aligned
          (by rw [h.cursor, cursor, show readLE u.mem (c.sp + 88) 8 = _ from number, width]
              exact hj)
          (by rw [h.cursor, word_slot]
              exact congrArg (· + word (8 * j)) base)
          access slot code write align at_.barrier live.barrier flag
      rw [← vpc, ← vr, ← vm] at step
      exact ⟨w, test.trans step, pc, sp, x27.trans h.thread, x5.trans h.count,
        ⟨x6.trans h.script.1, x7.trans h.script.2.1, x8.trans h.script.2.2⟩, x9.trans h.index,
        by rw [x10, h.cursor, word_next],
        by rw [mem, h.mem, pass, scriptEdit, ite_eq_right same]⟩
  have writes : Changes c.rows m t.mem := by
    rw [last.mem]
    exact Copy.writes_in (edits.array at_.fitsIn le_rfl)
  obtain ⟨u, test, pc, regs, mem⟩ := signingTest (r := t.regs)
    (fixed.after at_ (Copy.writes_rows writes)).code at_.text (last.cursor.trans last.count.symm)
  rw [← last.pc] at test
  exact ⟨u, path.trans test, pc, by rw [regs]; exact last.stack, by rw [regs]; exact last.thread,
    by rw [regs]; exact last.index, mem.trans last.mem⟩

/-- What every step on an output record needs. -/
private theorem output_facts (at_ : Place p c) (fixed : Fixed c m) (hj : j < c.numOut) :
    DataAccess p.readable (c.outs + word (8 * j)) 8 ∧
    readLE m (c.outs + word (8 * j)) 8 = c.output j ∧
    DisjointRead (c.output j) 32 btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size ∧
    Span p.writable (c.output j) 32 ∧ (c.output j).toNat % 8 = 0 ∧
    DisjointRead (c.output j) 32 btcdRV64Barrier 4 ∧ DisjointRead (c.output j) 32 c.sp 296 ∧
    DisjointRead (c.output j) 32 (c.outs + word (8 * j)) 8 :=
  ⟨slot_access at_.outs at_.outsAligned hj, fixed.outs j hj,
    row_clear (at_.codeAway (c.outRow, 32 * c.numOut) (by simp [Copy.writes, Copy.rows])) hj,
    row_span at_.outRow hj, row_aligned at_.outAligned (by decide),
    row_clear (at_.barrierAway (c.outRow, 32 * c.numOut) (by simp [Copy.writes, Copy.rows])) hj,
    row_clear (at_.frame (c.outRow, 32 * c.numOut) (by simp [Copy.rows])) hj,
    (row_clear (at_.outsAway (c.outRow, 32 * c.numOut) (by simp [Copy.writes, Copy.rows])) hj).field
      (8 * j) 8 (by omega)⟩

/-- The state of the output loop before the record j. -/
structure BlanksAt (c : Copy) (m : Memory) (i : Nat) (g : Word) (j : Nat) (s : State) : Prop where
  /-- Execution is at the loop test. -/
  pc : s.pc = btcdRV64CalcSignatureHashBase + 614
  /-- The stack pointer. -/
  stack : s.regs 2 = c.sp
  /-- The goroutine. -/
  thread : s.regs 27 = g
  /-- The counter. -/
  cursor : s.regs 5 = word j
  /-- The signed index. -/
  index : s.regs 9 = word i
  /-- The visited records are blank. -/
  mem : s.mem = pass (blankEdit c) m j

/-- The output loop blanks every output before the signed index. -/
theorem BlanksAt.run (start : BlanksAt c m i g 0 s) (at_ : Place p c) (fixed : Fixed c m)
    (inside : i < c.numOut) (table : readLE m (c.sp + 104) 8 = c.outs)
    (count : readLE m (c.sp + 112) 8 = word (i + 1)) :
    CheckedArrives p s (fun t => t.pc = btcdRV64CalcSignatureHashBase + 702 ∧ t.regs 2 = c.sp ∧
      t.regs 27 = g ∧ t.regs 9 = word i ∧ t.regs 5 = readLE m (c.sp + 88) 8 ∧
      t.regs 6 = word 0 ∧ t.mem = pass (blankEdit c) m i) := by
  have bound := at_.outputs
  have edits := blankEdit_local (c := c)
  obtain ⟨t, path, last⟩ := Core.Copy.run (n := i) (rel := CheckedStep p)
    (BlanksAt c m i g) s start fun j hj u h => by
      have writes : Changes c.rows m u.mem := by
        rw [h.mem]
        exact Copy.writes_out (edits.array at_.fitsOut (by omega))
      have live := fixed.after at_ (Copy.writes_rows writes)
      have number := (at_.word writes 112 8 (by decide)).trans count
      have base := (at_.word writes 104 8 (by decide)).trans table
      obtain ⟨access, slot, code, write, align, flag, frame, entry⟩ :=
        output_facts (j := j) at_ live (by omega)
      have cursor : (word j).toNat = j := word_small (by omega)
      obtain ⟨w, step, pc, sp, x5, x9, x27, mem⟩ :=
        signingBlankStep (r := u.regs) (row := c.output j) (slot := c.outs + word (8 * j))
          live.code at_.text h.stack at_.read at_.aligned
          (by rw [h.cursor, cursor, show readLE u.mem (c.sp + 112) 8 = _ from number,
                word_small (by omega)]
              omega)
          (by rw [h.cursor, word_slot]
              exact congrArg (· + word (8 * j)) base)
          access slot write align
          (by rw [h.cursor, h.index, word_signed (by omega), word_signed (by omega)]
              exact_mod_cast hj)
          code frame entry at_.barrier live.barrier flag
      rw [← h.pc] at step
      exact ⟨w, step, pc, sp, x27.trans h.thread, by rw [x5, h.cursor, word_next],
        x9.trans h.index, by rw [mem, h.mem, pass, blankEdit]⟩
  have writes : Changes c.rows m t.mem := by
    rw [last.mem]
    exact Copy.writes_out (edits.array at_.fitsOut inside.le)
  obtain ⟨u, test, pc, sp, x5, x6, x9, x27, mem⟩ := signingBlankExit (r := t.regs)
    (fixed.after at_ (Copy.writes_rows writes)).code at_.text last.stack at_.read at_.aligned
    (last.cursor.trans last.index.symm)
  rw [← last.pc] at test
  exact ⟨u, path.trans test, pc, sp, x27.trans last.thread, x9.trans last.index,
    x5.trans (at_.word writes 88 8 (by decide)), x6, mem.trans last.mem⟩

/-- The state of the sequence loop before the record j. NONE and SINGLE have
their own copies of the loop. -/
structure SequencesAt (c : Copy) (m : Memory) (none : Bool) (i : Nat) (g : Word) (j : Nat)
    (s : State) : Prop where
  /-- Execution is at the loop test. -/
  pc : s.pc = btcdRV64CalcSignatureHashBase + (if none then 754 else 702)
  /-- The stack pointer. -/
  stack : s.regs 2 = c.sp
  /-- The goroutine. -/
  thread : s.regs 27 = g
  /-- The number of inputs. -/
  count : s.regs 5 = word c.numIn
  /-- The counter. -/
  cursor : s.regs 6 = word j
  /-- The signed index. -/
  index : s.regs 9 = word i
  /-- The sequences of the visited records are clear. -/
  mem : s.mem = pass (sequenceEdit c i) m j

/-- The sequence loop clears the sequence of every input except the signed one. -/
theorem SequencesAt.run {none : Bool} (start : SequencesAt c m none i g 0 s) (at_ : Place p c)
    (fixed : Fixed c m) (small : i < 2 ^ 64) (table : readLE m (c.sp + 80) 8 = c.ins)
    (count : readLE m (c.sp + 88) 8 = word c.numIn) :
    CheckedArrives p s (fun t => t.pc = btcdRV64CalcSignatureHashBase + 414 ∧ t.regs 2 = c.sp ∧
      t.regs 27 = g ∧ t.regs 9 = word i ∧ t.mem = pass (sequenceEdit c i) m c.numIn) := by
  have bound := at_.inputs
  have edits := sequenceEdit_local (c := c) (i := i)
  obtain ⟨t, path, last⟩ := Core.Copy.run (n := c.numIn) (rel := CheckedStep p)
    (SequencesAt c m none i g) s start fun j hj u h => by
      have writes : Changes c.rows m u.mem := by
        rw [h.mem]
        exact Copy.writes_in (edits.array at_.fitsIn hj.le)
      have live := fixed.after at_ (Copy.writes_rows writes)
      have number := (at_.word writes 88 8 (by decide)).trans count
      have base := (at_.word writes 80 8 (by decide)).trans table
      obtain ⟨access, slot, code, write, align, _⟩ := input_facts at_ live hj
      have cursor : (word j).toNat = j := word_small (by omega)
      obtain ⟨w, step, pc, sp, x5, x6, x9, x27, mem⟩ :=
        signingSequenceStep (r := u.regs) (row := c.input j) (slot := c.ins + word (8 * j)) none
          live.code at_.text h.stack at_.read at_.aligned
          (by rw [h.cursor, cursor, show readLE u.mem (c.sp + 88) 8 = _ from number,
                word_small (by omega)]
              exact hj)
          (by rw [h.cursor, word_slot]
              exact congrArg (· + word (8 * j)) base)
          access slot write align code
          (by rw [h.cursor, h.count, word_signed (by omega), word_signed (by omega)]
              exact_mod_cast hj)
      rw [← h.pc] at step
      refine ⟨w, step, pc, sp, x27.trans h.thread, x5.trans h.count,
        by rw [x6, h.cursor, word_next], x9.trans h.index, ?_⟩
      rw [mem, h.cursor, h.index, h.mem, pass, sequenceEdit]
      by_cases same : j = i
      · rw [ite_eq_left (by rw [same]), ite_eq_left same]
      rw [ite_eq_right (fun eq => same ((word_eq small (by omega)).mp eq)), ite_eq_right same]
  have writes : Changes c.rows m t.mem := by
    rw [last.mem]
    exact Copy.writes_in (edits.array at_.fitsIn le_rfl)
  obtain ⟨u, test, pc, regs, mem⟩ := signingSequenceExit (r := t.regs) none
    (fixed.after at_ (Copy.writes_rows writes)).code at_.text (last.cursor.trans last.count.symm)
  rw [← last.pc] at test
  exact ⟨u, path.trans test, pc, by rw [regs]; exact last.stack, by rw [regs]; exact last.thread,
    by rw [regs]; exact last.index, mem.trans last.mem⟩

end BtcLean.Impl.ISA.RV64.Legacy
