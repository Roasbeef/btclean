import BtcLean.Impl.ISA.RV64.CloneInputStart

/-!
  # A finished array of copied records in RV64 shallowCopyTx

  Checked claims:
  * A finished array stays finished while its bytes stay the same.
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

/-- A finished array: every record is a copy of an original at the entry, and
every pointer leads to its record. -/
structure Copied (d : TableCopy) (m heap : Memory) : Prop where
  /-- The records. -/
  bytes : ∀ q < d.size, ∀ b < d.width, heap (d.row q + word b) = m (d.src q + word b)
  /-- The pointers. -/
  slots : ∀ q < d.size, readLE heap (d.slot q) 8 = d.row q

/-- A finished array stays finished while its bytes stay the same. -/
theorem Copied.after (copied : Copied d m heap)
    (rows : ∀ i < d.width * d.size, out (d.rows + word i) = heap (d.rows + word i))
    (table : ∀ i < 8 * d.size, out (d.table + word i) = heap (d.table + word i)) :
    Copied d m out where
  bytes q hq b hb := by
    refine Eq.trans ?_ (copied.bytes q hq b hb)
    have inside : d.width * q + b < d.width * d.size := by
      have := Nat.mul_le_mul_left d.width (Nat.succ_le_of_lt hq)
      rw [Nat.mul_succ] at this
      omega
    have eq := rows _ inside
    rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at eq
  slots q hq := by
    refine Eq.trans ?_ (copied.slots q hq)
    exact Spend.read_same table (by omega)

/-- The end of a loop is a finished array. -/
theorem Loop.copied {from_ : Word} (loop : Loop p H c d from_ m heap)
    (still : Still H c spent m heap) (done : d.Done heap d.size out) : Copied d m out where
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
