import BtcLean.Impl.ISA.RV64.LegacyBlanksLoop

/-!
  # The sequence loop of RV64 calcSignatureHash

  For SIGHASH_NONE and SIGHASH_SINGLE the routine clears the sequences of all
  inputs except the signed one. Each of the two types has its own copy of the
  loop. The number of records is arbitrary.

  Checked claims:
  * Each copy ends in the memory of its pass over the input records.
  * It keeps the stack pointer, the goroutine and the signed index.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Spend.Signing
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend (rowAt pass)

variable {p : Permissions} {c : Copy} {m : Memory} {i j : Nat} {ptr len cap g : Word} {s : State}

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
        exact Copy.writes_in (edits.array at_.room.fitsIn hj.le)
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
    exact Copy.writes_in (edits.array at_.room.fitsIn le_rfl)
  obtain ⟨u, test, pc, regs, mem⟩ := signingSequenceExit (r := t.regs) none
    (fixed.after at_ (Copy.writes_rows writes)).code at_.text (last.cursor.trans last.count.symm)
  rw [← last.pc] at test
  exact ⟨u, path.trans test, pc, by rw [regs]; exact last.stack, by rw [regs]; exact last.thread,
    by rw [regs]; exact last.index, mem.trans last.mem⟩

end BtcLean.Impl.ISA.RV64.Legacy
