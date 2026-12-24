import BtcLean.Impl.ISA.RV64.CloneLoopMid

/-!
  # The state of the RV64 loop that copies the inputs

  The state describes the registers at the test of the loop, before each
  record.
-/

namespace BtcLean.Impl.ISA.RV64.Clone

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend (rowAt TableCopy)
open BtcLean.Impl.ISA.Spend.TxRead (count entry)

variable {p : Permissions} {lib : Library} {H : GoHeap} {c : Call} {m heap out : Memory}
  {spent n k j : Nat} {a b x row table : Word} {s t : State}

variable {d : TableCopy} {from_ : Word}

/-- The first loop at its test. -/
structure InputsAt (c : Call) (m heap : Memory) (row table : Word) (j : Nat) (t : State) :
    Prop where
  /-- Execution is at the test. -/
  pc : t.pc = btcdRV64ShallowCopyTxBase + 234
  /-- The stack pointer. -/
  stack : t.regs 2 = c.sp
  /-- The goroutine. -/
  thread : t.regs 27 = c.thread
  /-- The transaction. -/
  tx : t.regs 5 = c.tx
  /-- The next entry of the original table. -/
  next : t.regs 6 = readLE m (c.tx + 8) 8 + word (8 * j)
  /-- The number of inputs, and the length of the new array. -/
  size : t.regs 7 = word (count m (c.tx + 8)) ∧ t.regs 8 = word (count m (c.tx + 8))
  /-- The counter. -/
  cursor : t.regs 9 = word j
  /-- The new array. -/
  rows : t.regs 10 = row
  /-- The visited records are copied. -/
  done : (inputs c m row table).Done heap j t.mem

end BtcLean.Impl.ISA.RV64.Clone
