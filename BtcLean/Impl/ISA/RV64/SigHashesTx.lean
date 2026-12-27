import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.Spend.BodyAlignedKept
import BtcLean.Impl.ISA.Spend.BodyFull
import BtcLean.Impl.ISA.Spend.SerializerSize

/-!
  # The transaction that btcd's newTxSigHashes hashes on RV64

  newTxSigHashes never stores to the transaction, so its facts are about the
  memory at the entry.

  Checked claims:
  * The numbers of inputs and outputs are small.
  * The facts stay valid while the bytes of the transaction do.
-/

namespace BtcLean.Impl.ISA.RV64.SigHashes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

/-- The transaction at `tx` can be read, stays in place and has a short
serialization. -/
structure Tx (p : Permissions) (I : Word → Prop) (start : Memory) (tx : Word) : Prop where
  /-- Every byte can be read and is an input of the call. -/
  spans : TxRead.Spans (fun x => p.readable x ∧ I x) start tx
  /-- The header, the tables and the records are aligned. -/
  lined : TxRead.Aligned start tx
  /-- The scripts have sufficient capacities. -/
  full : TxRead.Full start tx
  /-- The serialization is shorter than 4 GiB. -/
  short : (Codec.encode (TxRead.body start tx)).length < 2 ^ 32

namespace Tx

variable {p : Permissions} {H : GoHeap} {A : StackArea} {I : Word → Prop} {start m : Memory}
  {tx g : Word}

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

/-- A word of the header can be read and keeps its value. -/
theorem field (h : Tx p I start tx) (f : GoFrame p H A g I start m) (off : Nat)
    (fits : off + 8 ≤ 64) (even : off % 8 = 0) : DataAccess p.readable (tx + word off) 8 ∧
      readLE m (tx + word off) 8 = readLE start (tx + word off) 8 := by
  have part := h.spans.header.field off 8 fits
  have align := h.lined.header
  refine ⟨⟨?_, part.mono fun _ h => h.1⟩, f.read (part.mono fun _ h => h.2)⟩
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
  omega

/-- The transaction stays the same. -/
theorem same (h : Tx p I start tx) (f : GoFrame p H A g I start m) :
    TxRead.body m tx = TxRead.body start tx := h.spans.body fun x mem => f.same x mem.2

/-- The facts stay valid. -/
theorem now (h : Tx p I start tx) (f : GoFrame p H A g I start m) : Tx p I m tx := by
  have same : ∀ x, p.readable x ∧ I x → m x = start x := fun x mem => f.same x mem.2
  exact ⟨h.spans.kept same, h.lined.kept same h.spans, h.full.kept same h.spans, by
    rw [h.same f]
    exact h.short⟩

end Tx

/-- The value of a word of eight bytes at an offset of an aligned address. -/
theorem lined_word {a : Word} {k : Nat} (align : a.toNat % 8 = 0) (even : k % 8 = 0) :
    (a + word k).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.RV64.SigHashes
