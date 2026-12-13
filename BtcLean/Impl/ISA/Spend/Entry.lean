import BtcLean.Impl.ISA.Initial
import BtcLean.Impl.ISA.X86.Access

/-!
  # The transaction fields read by NewEngine

  Both Go ABIs pass the transaction pointer and input index in registers.
  The constructor follows the input pointer slice to a scriptSig header.
  The two stack frames occupy 296 bytes including outgoing call space
  and the incoming argument spills.

  Checked claims:
  * The transaction fields survive writes inside the constructor frame.
  * An in-range index passes both signed bounds checks.
  * Frame permissions cover the aligned spill slots on each target.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word word_signed)
open BtcLean.Impl.ISA.RV64 (Span DataAccess)
open BtcLean.Impl.ISA.X86 (UserSpan)

/-- A field of the transaction or selected input is readable, outside
the frame and initially contains its represented word. -/
def Field (permit : Word → Nat → Prop) (m : Memory) (sp a v : Word) : Prop :=
  permit a 8 ∧ DisjointRead sp 296 a 8 ∧ readLE m a 8 = v

/-- The constructor can still read the field after spilling its arguments. -/
theorem Field.read {permit : Word → Nat → Prop} {m heap : Memory} {sp a v : Word}
    (h : Field permit m sp a v) (frame : Scan.Framed m heap sp 296) :
    readLE heap a 8 = v := (frame a 8 h.2.1).trans h.2.2

/-- The observed part of the MsgTx and TxIn at a valid index. The script
payload and the witness are not read when both scripts are empty. -/
structure Entry (permit : Word → Nat → Prop) (m : Memory) (sp tx idx : Word)
    (i count len : Nat) where
  /-- The backing array of input pointers. -/
  slots : Word
  /-- The selected input object. -/
  input : Word
  /-- The scriptSig data pointer. -/
  script : Word
  /-- The scriptSig capacity in bytes. -/
  cap : Word
  /-- The selected index is in range. -/
  valid : i < count
  /-- The slice length is representable as a nonnegative Go int. -/
  fits : count < 2 ^ 63
  /-- The argument encodes the selected index. -/
  index : idx = word i
  /-- The input count is the length of the transaction input slice. -/
  size : Field permit m sp (tx + 16) (word count)
  /-- The slice data field points to the pointer array. -/
  data : Field permit m sp (tx + 8) slots
  /-- Scaling the index by eight selects the intended object. -/
  slot : Field permit m sp (slots + (idx <<< 3)) input
  /-- The input stores the scriptSig pointer. -/
  ptr : Field permit m sp (input + 40) script
  /-- The input stores the scriptSig length. -/
  length : Field permit m sp (input + 48) (word len)
  /-- The input stores the scriptSig capacity. -/
  capacity : Field permit m sp (input + 56) cap

variable {permit : Word → Nat → Prop} {m : Memory} {sp tx idx : Word} {i count len : Nat}

/-- The machine index cannot be negative. -/
theorem Entry.nonneg (e : Entry permit m sp tx idx i count len) : 0 ≤ idx.toInt := by
  rw [e.index, word_signed (e.valid.trans e.fits)]
  exact Int.natCast_nonneg i

/-- The signed comparison against the observed input count succeeds. -/
theorem Entry.lt (e : Entry permit m sp tx idx i count len) :
    idx.toInt < (word count).toInt := by
  rw [e.index, word_signed (e.valid.trans e.fits), word_signed e.fits]
  exact Int.ofNat_lt.mpr e.valid

variable {allow : Word → Prop} {off : Word} {n size : Nat}

/-- Single-byte stores and aligned four- and eight-byte spills fit inside an aligned RV64 frame. -/
theorem rvSlot (frame : Span allow sp size) (aligned : sp.toNat % 8 = 0)
    (fits : off.toNat + n ≤ size) (width : n = 1 ∨ n = 4 ∨ n = 8) (slot : off.toNat % n = 0) :
    DataAccess allow (sp + off) n := by
  constructor
  · have limit := frame.1
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (show sp.toNat + off.toNat < 2 ^ 64 by omega)]
    rcases width with rfl | rfl | rfl <;> omega
  · simpa using frame.field off.toNat n fits

/-- A spill inside the x86-64 frame uses canonical permitted bytes. -/
theorem xSlot (frame : UserSpan allow sp size) (fits : off.toNat + n ≤ size) :
    UserSpan allow (sp + off) n := by
  simpa using frame.field off.toNat n fits

end BtcLean.Impl.ISA.Spend
