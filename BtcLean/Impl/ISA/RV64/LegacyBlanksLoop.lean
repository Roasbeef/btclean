import BtcLean.Impl.ISA.RV64.LegacyScriptsLoop

/-!
  # The output loop of RV64 calcSignatureHash

  For SIGHASH_SINGLE the loop blanks every output before the signed index.

  Checked claims:
  * The loop ends in the memory of its pass over these records.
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
        exact Copy.writes_out (edits.array at_.room.fitsOut (by omega))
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
        x9.trans h.index, by rw [mem, h.mem, pass, blankEdit]; rfl⟩
  have writes : Changes c.rows m t.mem := by
    rw [last.mem]
    exact Copy.writes_out (edits.array at_.room.fitsOut inside.le)
  obtain ⟨u, test, pc, sp, x5, x6, x9, x27, mem⟩ := signingBlankExit (r := t.regs)
    (fixed.after at_ (Copy.writes_rows writes)).code at_.text last.stack at_.read at_.aligned
    (last.cursor.trans last.index.symm)
  rw [← last.pc] at test
  exact ⟨u, path.trans test, pc, sp, x27.trans last.thread, x9.trans last.index,
    x5.trans (at_.word writes 88 8 (by decide)), x6, mem.trans last.mem⟩

end BtcLean.Impl.ISA.RV64.Legacy
