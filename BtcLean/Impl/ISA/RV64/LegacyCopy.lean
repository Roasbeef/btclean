import BtcLean.Impl.ISA.RV64.DeletionSite
import BtcLean.Impl.ISA.RV64.ExecuteSigningBlankStep
import BtcLean.Impl.ISA.RV64.ExecuteSigningSelectRow
import BtcLean.Impl.ISA.RV64.ExecuteSigningSequenceStep
import BtcLean.Impl.ISA.Spend.RowPass

/-!
  # The working copy of a transaction in RV64 calcSignatureHash

  The routine edits a private copy of the transaction. The copy consists of a
  header in the frame, two tables of pointers and two arrays of records. This
  module names their addresses and the three edits of a record.

  Checked claims:
  * Each edit writes only its own record.
  * The edits keep the tables, the frame and the code.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute (signingWrite blankRow)
open BtcLean.Impl.ISA.RV64.Deletion (codeApart)
open BtcLean.Impl.ISA.Spend (rowAt RowEdit store_point)

/-- The addresses and sizes of one working copy. -/
structure Copy where
  /-- The base of the 240-byte frame. -/
  sp : Word
  /-- The table of input pointers. -/
  ins : Word
  /-- The table of output pointers. -/
  outs : Word
  /-- The first input record. -/
  inRow : Word
  /-- The first output record. -/
  outRow : Word
  /-- The number of inputs. -/
  numIn : Nat
  /-- The number of outputs. -/
  numOut : Nat

/-- The address of an input record. -/
def Copy.input (c : Copy) (j : Nat) : Word := rowAt c.inRow 96 j

/-- The address of an output record. -/
def Copy.output (c : Copy) (j : Nat) : Word := rowAt c.outRow 32 j

/-- The two arrays of records. -/
def Copy.rows (c : Copy) : List (Word × Nat) :=
  [(c.inRow, 96 * c.numIn), (c.outRow, 32 * c.numOut)]

/-- The frame with the argument slots, and the two arrays. -/
def Copy.writes (c : Copy) : List (Word × Nat) := (c.sp, 296) :: c.rows

/-- The permissions and distances of a working copy. -/
structure Place (p : Permissions) (c : Copy) : Prop where
  /-- The routine is executable. -/
  text : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size
  /-- The frame is aligned. -/
  aligned : c.sp.toNat % 8 = 0
  /-- The frame and the argument slots can be written. -/
  write : Span p.writable c.sp 296
  /-- They can be read. -/
  read : Span p.readable c.sp 296
  /-- The input table can be read. -/
  ins : Span p.readable c.ins (8 * c.numIn)
  /-- It is aligned. -/
  insAligned : c.ins.toNat % 8 = 0
  /-- The output table can be read. -/
  outs : Span p.readable c.outs (8 * c.numOut)
  /-- It is aligned. -/
  outsAligned : c.outs.toNat % 8 = 0
  /-- The input records can be written. -/
  inRow : Span p.writable c.inRow (96 * c.numIn)
  /-- They are aligned. -/
  inAligned : c.inRow.toNat % 8 = 0
  /-- The output records can be written. -/
  outRow : Span p.writable c.outRow (32 * c.numOut)
  /-- They are aligned. -/
  outAligned : c.outRow.toNat % 8 = 0
  /-- The write barrier flag can be read. -/
  barrier : DataAccess p.readable btcdRV64Barrier 4
  /-- The records do not overlap the frame. -/
  frame : Clear c.rows c.sp 296
  /-- No write reaches the input table. -/
  insAway : Clear c.writes c.ins (8 * c.numIn)
  /-- No write reaches the output table. -/
  outsAway : Clear c.writes c.outs (8 * c.numOut)
  /-- No write reaches the barrier flag. -/
  barrierAway : Clear c.writes btcdRV64Barrier 4
  /-- The two arrays do not overlap. -/
  apart : DisjointRead c.inRow (96 * c.numIn) c.outRow (32 * c.numOut)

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

/-- A row lies in its array. -/
theorem row_span {P : Word → Prop} {base : Word} {width n : Nat}
    (all : Span P base (width * n)) (lt : j < n) : Span P (rowAt base width j) width := by
  refine all.field (width * j) width ?_
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ lt

/-- A row of an aligned array is aligned. -/
theorem row_aligned {base : Word} {width : Nat} (even : base.toNat % 8 = 0)
    (step : width % 8 = 0) : (rowAt base width j).toNat % 8 = 0 := by
  have wide : width * j % 8 = 0 := by rw [Nat.mul_mod, step, Nat.zero_mul, Nat.zero_mod]
  rw [rowAt, word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- What stays clear of an array stays clear of each row. -/
theorem row_clear {base a : Word} {width n k : Nat} (gap : DisjointRead base (width * n) a k)
    (lt : j < n) : DisjointRead (rowAt base width j) width a k := by
  refine gap.storeField (width * j) width ?_
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ lt

/-- The step of the first loop. It installs the script in the signed input and
clears the script of every other input. -/
def scriptEdit (c : Copy) (i : Nat) (ptr len cap : Word) (j : Nat) (m : Memory) : Memory :=
  if j = i then signingWrite m (c.input j) ptr len cap else signingWrite m (c.input j) 0 0 0

/-- The step of the output loop. It blanks an output. -/
def blankEdit (c : Copy) (j : Nat) (m : Memory) : Memory := blankRow m (c.output j)

/-- The step of the sequence loop. It clears the sequence of every input
except the signed one. -/
def sequenceEdit (c : Copy) (i j : Nat) (m : Memory) : Memory :=
  if j = i then m else storeLE 4 m (c.input j + 88) 0

private theorem writes_keep (row : Word) (m : Memory) :
    Changes [(row, 96)] m (signingWrite m row ptr len cap) := by
  unfold signingWrite
  have mem : (row, 96) ∈ [(row, 96)] := List.mem_singleton_self _
  exact ((Changes.store (off := 48) mem (by decide) rfl _ _).trans
    (.store (off := 56) mem (by decide) rfl _ _)).trans (.store (off := 40) mem (by decide) rfl _ _)

private theorem writes_point (row x : Word) (same : heap x = m x) :
    signingWrite heap row ptr len cap x = signingWrite m row ptr len cap x := by
  unfold signingWrite
  exact store_point _ _ _ _ (store_point _ _ _ _ (store_point _ _ _ _ same))

/-- The script step is local to its record. -/
theorem scriptEdit_local : RowEdit c.inRow 96 (scriptEdit c i ptr len cap) where
  keep j m := by
    unfold scriptEdit
    split <;> exact writes_keep _ _
  point j m heap x same := by
    unfold scriptEdit
    split <;> exact writes_point _ _ same

/-- The output step is local to its record. -/
theorem blankEdit_local : RowEdit c.outRow 32 (blankEdit c) where
  keep j m := Changes.framed Execute.blankRow_frame (List.mem_singleton_self _)
  point j m heap x same := by
    unfold blankEdit blankRow
    exact store_point _ _ _ _ (store_point _ _ _ _ (store_point _ _ _ _ (store_point _ _ _ _ same)))

/-- The sequence step is local to its record. -/
theorem sequenceEdit_local : RowEdit c.inRow 96 (sequenceEdit c i) where
  keep j m := by
    unfold sequenceEdit
    split
    · exact .refl
    exact .store (off := 88) (List.mem_singleton_self _) (by decide) rfl _ _
  point j m heap x same := by
    unfold sequenceEdit
    split
    · exact same
    exact store_point _ _ _ _ same

end BtcLean.Impl.ISA.RV64.Legacy
