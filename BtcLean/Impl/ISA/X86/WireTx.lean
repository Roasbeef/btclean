import BtcLean.Impl.ISA.Spend.BodyAligned
import BtcLean.Impl.ISA.Spend.BodyFull
import BtcLean.Impl.ISA.Spend.SerializerSize
import BtcLean.Impl.ISA.X86.GoEnter

/-!
  # The transaction that the x86-64 wire writers read

  The writers never store to the transaction, so its facts are about the
  memory at the entry.

  Checked claims:
  * A short serialization has few inputs and few outputs.
  * The header holds the version, the lock time and the two counts.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

/-- The transaction at `tx` can be read, stays in place and has a short
serialization. -/
structure Tx (p : Permissions) (I : Word → Prop) (start : Memory) (tx : Word) : Prop where
  /-- Every byte can be read and is an input of the call. -/
  spans : TxRead.Spans (fun x => p.readable x ∧ I x) start tx
  /-- The scripts have sufficient capacities. -/
  full : TxRead.Full start tx
  /-- The serialization is shorter than 4 GiB. -/
  short : (Codec.encode (TxRead.body start tx)).length < 2 ^ 32

namespace Tx

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {start m : Memory} {tx sp g : Word}
  {depth top : Nat}

/-- The number of inputs is small. -/
theorem inputs (h : Tx p I start tx) : TxRead.count start (tx + 8) < 2 ^ 32 := by
  have few := SerializerSize.inputs (body := TxRead.body start tx)
  rw [show (TxRead.body start tx).inputs.val.length = _ from TxRead.table_length] at few
  exact few.trans_lt h.short

/-- The number of outputs is small. -/
theorem outputs (h : Tx p I start tx) : TxRead.count start (tx + 32) < 2 ^ 32 := by
  have few := SerializerSize.outputs (body := TxRead.body start tx)
  rw [show (TxRead.body start tx).outputs.val.length = _ from TxRead.table_length] at few
  exact few.trans_lt h.short

/-- A field of the header can be read and keeps its value. -/
theorem field (h : Tx p I start tx) (user : Canonical p)
    (f : GoFrame p H ⟨sp, depth, top⟩ g I start m) (off n : Nat) (fits : off + n ≤ 64) :
    UserSpan p.readable (tx + BitVec.ofNat 64 off) n ∧
      readLE m (tx + BitVec.ofNat 64 off) n = readLE start (tx + BitVec.ofNat 64 off) n := by
  have part := h.spans.header.field off n fits
  exact ⟨user.read (part.mono fun _ h => h.1), f.read (part.mono fun _ h => h.2)⟩

/-- The low half of a word is the number in its first four bytes. -/
theorem low_word (m : Memory) (a : Word) :
    (readLE m a 4).truncate 32 = (readLE m a 8).truncate 32 := by
  simp only [readLE]
  bv_decide

/-- The version. -/
theorem version : (readLE start tx 4).truncate 32 = (TxRead.body start tx).version.toBitVec :=
  low_word _ _

/-- The lock time. -/
theorem lockTime :
    (readLE start (tx + 56) 4).truncate 32 = (TxRead.body start tx).lockTime.toBitVec :=
  low_word _ _

/-- The length of a slice as a register value. -/
theorem count_word (base : Word) : readLE m (base + 8) 8 = word (TxRead.count m base) := by
  rw [TxRead.count, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The routine can read the number of inputs. -/
theorem input_count (h : Tx p I start tx) (user : Canonical p)
    (f : GoFrame p H ⟨sp, depth, top⟩ g I start m) : UserSpan p.readable (tx + 16) 8 ∧
      readLE m (tx + 16) 8 = word (TxRead.count start (tx + 8)) := by
  have part := h.field user f 16 8 (by decide)
  refine ⟨part.1, part.2.trans ?_⟩
  rw [← count_word, BitVec.add_assoc]
  rfl

/-- The routine can read the number of outputs. -/
theorem output_count (h : Tx p I start tx) (user : Canonical p)
    (f : GoFrame p H ⟨sp, depth, top⟩ g I start m) : UserSpan p.readable (tx + 40) 8 ∧
      readLE m (tx + 40) 8 = word (TxRead.count start (tx + 32)) := by
  have part := h.field user f 40 8 (by decide)
  refine ⟨part.1, part.2.trans ?_⟩
  rw [← count_word, BitVec.add_assoc]
  rfl

/-- The routine can read the address of the input table. -/
theorem input_table (h : Tx p I start tx) (user : Canonical p)
    (f : GoFrame p H ⟨sp, depth, top⟩ g I start m) : UserSpan p.readable (tx + 8) 8 ∧
      readLE m (tx + 8) 8 = readLE start (tx + 8) 8 := h.field user f 8 8 (by decide)

/-- The routine can read the address of the output table. -/
theorem output_table (h : Tx p I start tx) (user : Canonical p)
    (f : GoFrame p H ⟨sp, depth, top⟩ g I start m) : UserSpan p.readable (tx + 32) 8 ∧
      readLE m (tx + 32) 8 = readLE start (tx + 32) 8 := h.field user f 32 8 (by decide)

end Tx

end BtcLean.Impl.ISA.X86.Wire
