import BtcLean.Impl.Btcd.RiscV.Text
import BtcLean.Impl.ISA.LegacyImages

/-!
  # The Go element types used to copy a transaction

  Each pointer table has an element type distinct from the record array
  it indexes. The pointer's element field connects the two allocation
  requests. Both layouts use the same field offsets and record sizes.

  Checked claims:
  * The linked input and output descriptors give strides of 96 and 32.
  * Both pointer types have stride eight and name the right record.
  * All four alignments, kind bytes and pointer prefixes agree on both ISAs.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages

/-- The record type and its pointer type determine the two allocation
strides and the extent of each pointer prefix. -/
structure TxTypeInfo (m : Memory) (typ ptr width prefixSize : Word) : Prop where
  /-- Each record occupies the stated number of bytes. -/
  size : readLE m typ 8 = width
  /-- The record's pointer prefix occupies the stated number of bytes. -/
  ptrs : readLE m (typ + 8) 8 = prefixSize
  /-- The record has eight-byte alignment. -/
  align : readLE m (typ + 21) 1 = 8
  /-- The record kind is struct. -/
  kind : readLE m (typ + 23) 1 = 25
  /-- Each table entry occupies one word. -/
  pointerSize : readLE m ptr 8 = 8
  /-- The entire table entry holds a pointer. -/
  pointerPrefix : readLE m (ptr + 8) 8 = 8
  /-- The table entry has eight-byte alignment. -/
  pointerAlign : readLE m (ptr + 21) 1 = 8
  /-- The table elements have pointer type. -/
  pointerKind : readLE m (ptr + 23) 1 = 22
  /-- The pointer descriptor names this record type as its element. -/
  element : readLE m (ptr + 48) 8 = typ

variable {m : Memory}

/-- Reading the two mapped descriptors establishes all record and
pointer fields from their respective linked images. -/
theorem TxTypeInfo.of_mapped {typ ptr width prefixSize : Word} {a b : Array (BitVec 8)}
    (body : Text.Mapped typ a m) (target : Text.Mapped ptr b m)
    (ra : a.size = 24) (rb : b.size = 56)
    (data : readLE (Text.text typ a) typ 8 = width ∧
      readLE (Text.text typ a) (typ + 8) 8 = prefixSize ∧
      readLE (Text.text typ a) (typ + 21) 1 = 8 ∧
      readLE (Text.text typ a) (typ + 23) 1 = 25)
    (entry : readLE (Text.text ptr b) ptr 8 = 8 ∧
      readLE (Text.text ptr b) (ptr + 8) 8 = 8 ∧
      readLE (Text.text ptr b) (ptr + 21) 1 = 8 ∧
      readLE (Text.text ptr b) (ptr + 23) 1 = 22 ∧
      readLE (Text.text ptr b) (ptr + 48) 8 = typ) :
    TxTypeInfo m typ ptr width prefixSize := by
  have x := Text.readText (by omega) body
  have y := Text.readText (by omega) target
  obtain ⟨size, ptrs, align, kind⟩ := data
  obtain ⟨sz, words, alignment, tag, elem⟩ := entry
  have first := x 0 8 (by omega)
  have second := y 0 8 (by omega)
  rw [show typ + BitVec.ofNat 64 0 = typ from BitVec.add_zero typ] at first
  rw [show ptr + BitVec.ofNat 64 0 = ptr from BitVec.add_zero ptr] at second
  exact ⟨first.trans size, (x 8 8 (by omega)).trans ptrs,
    (x 21 1 (by omega)).trans align, (x 23 1 (by omega)).trans kind,
    second.trans sz, (y 8 8 (by omega)).trans words,
    (y 21 1 (by omega)).trans alignment, (y 23 1 (by omega)).trans tag,
    (y 48 8 (by omega)).trans elem⟩

/-- The RV64 input pointer names the linked 96-byte record
with a 72-byte pointer prefix. -/
theorem TxTypeInfo.rv64Input
    (body : Text.Mapped btcdRV64TxInTypeBase btcdRV64TxInType m)
    (target : Text.Mapped btcdRV64TxInPointerTypeBase btcdRV64TxInPointerType m) :
    TxTypeInfo m btcdRV64TxInTypeBase btcdRV64TxInPointerTypeBase 96 72 :=
  of_mapped body target rfl rfl (by decide +kernel) (by decide +kernel)

/-- The RV64 output pointer names the linked 32-byte record
with a 16-byte pointer prefix. -/
theorem TxTypeInfo.rv64Output
    (body : Text.Mapped btcdRV64TxOutTypeBase btcdRV64TxOutType m)
    (target : Text.Mapped btcdRV64TxOutPointerTypeBase btcdRV64TxOutPointerType m) :
    TxTypeInfo m btcdRV64TxOutTypeBase btcdRV64TxOutPointerTypeBase 32 16 :=
  of_mapped body target rfl rfl (by decide +kernel) (by decide +kernel)

/-- The x86-64 input pointer names the linked 96-byte record
with a 72-byte pointer prefix. -/
theorem TxTypeInfo.amd64Input
    (body : Text.Mapped btcdAMD64TxInTypeBase btcdAMD64TxInType m)
    (target : Text.Mapped btcdAMD64TxInPointerTypeBase btcdAMD64TxInPointerType m) :
    TxTypeInfo m btcdAMD64TxInTypeBase btcdAMD64TxInPointerTypeBase 96 72 :=
  of_mapped body target rfl rfl (by decide +kernel) (by decide +kernel)

/-- The x86-64 output pointer names the linked 32-byte record
with a 16-byte pointer prefix. -/
theorem TxTypeInfo.amd64Output
    (body : Text.Mapped btcdAMD64TxOutTypeBase btcdAMD64TxOutType m)
    (target : Text.Mapped btcdAMD64TxOutPointerTypeBase btcdAMD64TxOutPointerType m) :
    TxTypeInfo m btcdAMD64TxOutTypeBase btcdAMD64TxOutPointerTypeBase 32 16 :=
  of_mapped body target rfl rfl (by decide +kernel) (by decide +kernel)

end BtcLean.Impl.ISA
