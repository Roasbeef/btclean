import BtcLean.Impl.ISA.RV64.CloneInputStart
import BtcLean.Impl.ISA.Spend.CopiedRows

/-!
  # A finished array of copied records in RV64 shallowCopyTx

  Checked claims:
  * Each copy loop ends with a finished array.
-/

namespace BtcLean.Impl.ISA.RV64.Clone

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend (rowAt TableCopy)
open BtcLean.Impl.ISA.Spend.TxRead (count entry)

variable {p : Permissions} {lib : Library} {H : GoHeap} {c : Call} {m heap out : Memory}
  {spent n k j : Nat} {a b x row : Word} {s t : State} {d : TableCopy}

/-- The end of a loop is a finished array. -/
theorem Loop.copied {from_ : Word} (loop : Loop p H c d from_ m heap)
    (still : Still H c spent m heap) (done : d.Done heap d.size out) : d.Copied m out where
  bytes q hq b hb := (done.bytes q hq b hb).trans (still.byte ((loop.src q hq).2 b hb))
  slots := done.slots

/-- The surroundings of the first loop. -/
theorem InputStart.loop {t : State} (h : InputStart p H c s a b row t) (enter : Entry p H c s) :
    Loop p H c (inputs c s.mem row a) (readLE s.mem (c.tx + 8) 8) s.mem t.mem where
  rows := h.rows
  table := h.ins
  apart := h.apart.2.1.flip
  origin := enter.tx.ins
  lined := enter.lined.ins
  lead _ _ := rfl
  src := enter.tx.input
  srcLined := enter.lined.input

end BtcLean.Impl.ISA.RV64.Clone
