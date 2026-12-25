import BtcLean.Impl.ISA.LoopSpared
import BtcLean.Impl.ISA.RV64.CheckVerify
import BtcLean.Impl.ISA.RV64.RecordCursorFits

/-!
  # The state of the script loop for btcd's RV64 signature opcodes

  The loop describes the memory by the state of the Script rule. The proofs of
  the signature opcodes need a list of inputs that stay the same. This module
  takes all bytes that these opcodes may not change as inputs, and it finds the
  current script.

  Checked claims:
  * The inputs of the loop belong to these bytes.
  * The current script and the last executed OP_CODESEPARATOR are in range.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Tokenizer (word)

variable {j : Job} {v : Visit} {m : Memory}

/-- The bytes that a signature opcode may not change. -/
abbrev kept (j : Job) (v : Visit) (m : Memory) : Word → Prop :=
  Spared j.H v.a (counters j.pl.vm) m

/-- The current script and the last executed OP_CODESEPARATOR. -/
abbrev cursor (j : Job) (v : Visit) : SigParse.Cursor :=
  ⟨j.pl.table, j.pl.count, j.pl.index, j.pl.text, j.pl.cap,
    v.st.codeSeparator.elim 0 (·.byteAfter)⟩

/-- No input of the loop lies in the two counters. -/
theorem input_out (given : Given j v m) : ∀ x, v.I x → Outside (counters j.pl.vm) x := by
  intro x mem r one
  have own (i : Nat) {r : Word × Nat}
      (eq : (cells j.pl v.conds v.room j.ctx.sigVersion)[i]? = some r) :=
    (given.holds.owned r (List.mem_of_getElem? eq)).apart x mem
  simp only [counters, List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl
  · exact own 1 (r := (j.pl.vm + 296, 8)) rfl
  exact own 4 (r := (j.pl.vm + 376, 8)) rfl

/-- The inputs of the loop stay the same. -/
theorem input_kept (given : Given j v m) : ∀ x, v.I x → kept j v m x :=
  spared_input given.frame (input_out given)

/-- The slice record of the current script. -/
theorem record_at : (cursor j v).record = j.pl.table + word (24 * j.pl.index) := by
  rw [SigParse.Cursor.record, word, word, Nat.mul_comm, BitVec.ofNat_mul]
  rfl

/-- The limits of the current script. -/
theorem cursor_fits (given : Given j v m)
    (list : j.pl.count < 2 ^ 63 ∧ (j.pl.table + word (24 * j.pl.index)).toNat % 8 = 0) :
    (cursor j v).Fits j.ctx.script where
  inside := ⟨given.holds.engine.index.2, list.1⟩
  aligned := by rw [record_at]; exact list.2
  room := ⟨given.holds.engine.size.1, given.holds.engine.size.2.1⟩
  cut := given.holds.separator.2

end BtcLean.Impl.ISA.RV64.Loop
