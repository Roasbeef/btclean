import BtcLean.Impl.ISA.RV64.ExecuteOpEndStart

/-!
  # The direct push and ordinary opcodes in scriptOpEnd

  Checked claims:
  * In bounds, a one-byte opcode above 78 advances the cursor by one.
  * At offset two, a direct push of 20 passes the remaining-length
    test and yields offset 23 without interpreting payload bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

variable {n : Nat} {bytes : List UInt8}

/-- The direct push at two and the four single-byte opcodes return
their next boundary through the same caller's link. -/
theorem opEndAdvance (mapped : Mapped btcdRV64ScriptOpEndBase btcdRV64ScriptOpEnd m)
    (ex : TextAccess p btcdRV64ScriptOpEndBase btcdRV64ScriptOpEnd.size)
    (read : DataAccess p.readable sp 8) (stack : r 2 = sp)
    (saved : readLE m sp 8 = btcdRV64FindAndDeleteBase + 324)
    (base : r 10 = 0x9000) (len : r 11 = 25) (idx : r 13 = word n) (bound : n < 25)
    (one : DataAccess p.readable (0x9000 + word n) 1)
    (op : if n = 2 then readLE m (0x9000 + word n) 1 = 20 else
      78 < (readLE m (0x9000 + word n) 1).toInt) :
    RunToRet (some p) ⟨btcdRV64ScriptOpEndBase + 42, r, m⟩ (fun t =>
      t.pc = btcdRV64FindAndDeleteBase + 324 ∧ t.mem = m ∧ t.regs 2 = sp + 8 ∧
      t.regs 27 = r 27 ∧ t.regs 10 = word (if n = 2 then 23 else n + 1)) := by
  have access : Need (some p) (fun p => TextAccess p btcdRV64ScriptOpEndBase
      btcdRV64ScriptOpEnd.size) := Need.some.mpr ex
  rv_block mapped
  rw [len, idx, ite_eq_right (by
    rw [word_signed (by omega)]
    change ¬decide (25 ≤ (n : Int)) = true
    simp; omega)]
  rv_block mapped
  rw [len, idx, ite_eq_right (by
    have lt : word n < 25 := by
      change (word n).toNat < 25
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact bound
    simpa using lt)]
  rv_block mapped
  rw [base, idx]
  refine ⟨one, ?_⟩
  by_cases direct : n = 2
  · subst n
    rw [ite_eq_left rfl] at op
    rw [op, ite_eq_right (by decide)]
    rv_block mapped
    rv_block mapped
    rw [len, ite_eq_left (by decide)]
    rv_block mapped
    rw [stack, saved]
    refine ⟨read, by decide, ?_⟩
    simp
  rw [ite_eq_right direct] at op
  rw [ite_eq_left (by exact decide_eq_true op)]
  rv_block mapped
  rw [stack, saved]
  refine ⟨read, by decide, ?_⟩
  simp [direct, word, BitVec.ofNat_add]

end BtcLean.Impl.ISA.RV64.Execute
