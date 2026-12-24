import BtcLean.Impl.ISA.RV64.LegacyCopyPlace
import BtcLean.Impl.ISA.Spend.SigningEdits
import BtcLean.Impl.ISA.Spend.SigningRoom

/-!
  # The working copy of a transaction in RV64 calcSignatureHash

  The edits of the copy write only the frame and the records.

  Checked claims:
  * The edits keep the tables, the frame and the code.
  * The two arrays of records do not wrap or overlap.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Spend.Signing
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute (signingWrite blankRow)
open BtcLean.Impl.ISA.RV64.Deletion (codeApart)
open BtcLean.Impl.ISA.Spend (rowAt RowEdit store_point)

/-- The memory contents that no edit changes. -/
structure Fixed (c : Copy) (m : Memory) : Prop where
  /-- The routine is loaded. -/
  code : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m
  /-- The write barrier is off. -/
  barrier : readLE m btcdRV64Barrier 4 = 0
  /-- Each input pointer leads to its record. -/
  ins : ∀ j < c.numIn, readLE m (c.ins + word (8 * j)) 8 = c.input j
  /-- Each output pointer leads to its record. -/
  outs : ∀ j < c.numOut, readLE m (c.outs + word (8 * j)) 8 = c.output j

variable {p : Permissions} {c : Copy} {m heap : Memory} {i j : Nat} {ptr len cap : Word}

/-- No write reaches the code. -/
theorem Place.codeAway (at_ : Place p c) : Clear c.writes btcdRV64CalcSignatureHashBase
    btcdRV64CalcSignatureHash.size := by
  intro r mem
  simp only [Copy.writes, Copy.rows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact codeApart at_.write at_.text.2
  · exact codeApart at_.inRow at_.text.2
  exact codeApart at_.outRow at_.text.2

/-- Writes to the frame and the records keep the fixed contents. -/
theorem Fixed.after (fixed : Fixed c m) (at_ : Place p c) (writes : Changes c.writes m heap) :
    Fixed c heap where
  code := writes.mapped at_.codeAway fixed.code
  barrier := (writes.read at_.barrierAway).trans fixed.barrier
  ins j hj := (writes.read (at_.insAway.field (8 * j) 8 (by omega))).trans (fixed.ins j hj)
  outs j hj := (writes.read (at_.outsAway.field (8 * j) 8 (by omega))).trans (fixed.outs j hj)

/-- The two arrays do not wrap or overlap. -/
theorem Place.room (at_ : Place p c) : Room c where
  fitsIn := by have := at_.inRow.1; omega
  fitsOut := by have := at_.outRow.1; omega
  apart := at_.apart

/-- A change of the input records is one of the permitted writes. -/
theorem Copy.writes_in (h : Changes [(c.inRow, 96 * c.numIn)] m heap) : Changes c.rows m heap :=
  h.mono (by simp [Copy.rows])

/-- A change of the output records is one of the permitted writes. -/
theorem Copy.writes_out (h : Changes [(c.outRow, 32 * c.numOut)] m heap) :
    Changes c.rows m heap :=
  h.mono (by simp [Copy.rows])

/-- A change of the records is one of the permitted writes. -/
theorem Copy.writes_rows (h : Changes c.rows m heap) : Changes c.writes m heap :=
  h.mono fun _ => List.mem_cons_of_mem _

/-- A write to the frame is one of the permitted writes. -/
theorem Copy.writes_frame (h : Scan.Framed m heap c.sp 296) : Changes c.writes m heap :=
  Changes.framed h (by simp [Copy.writes])

/-- A frame word is untouched by changes of the records. -/
theorem Place.word (at_ : Place p c) (writes : Changes c.rows m heap) (off n : Nat)
    (fits : off + n ≤ 296) :
    readLE heap (c.sp + BitVec.ofNat 64 off) n = readLE m (c.sp + BitVec.ofNat 64 off) n :=
  writes.read (at_.frame.field off n fits)

end BtcLean.Impl.ISA.RV64.Legacy
