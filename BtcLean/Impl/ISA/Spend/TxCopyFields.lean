import BtcLean.Impl.ISA.Spend.TxCopyPrefix
import BtcLean.Impl.ISA.Spend.TxRecord

/-!
  # Fields of a copied transaction record

  Checked claims:
  * Every little-endian field of the destination row reads the source value.
  * The destination row has the same typed input or output and script
    pointer, including the original nil witness header on each input.
-/

namespace BtcLean.Impl.ISA.Spend.TxCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

variable {source m : Memory} {old base script : Word}
  {n : Nat} {x : TxIn} {y : TxOut}

/-- The destination and source agree on each of the record's bytes. -/
def Record (source m : Memory) (old base : Word) (n : Nat) : Prop :=
  ∀ k, k < n → m (base + word k) = source (old + word k)

/-- Reading any field inside a copied row gives the original value. -/
theorem Record.read (same : Record source m old base n)
    (off size : Nat) (fits : off + size ≤ n) :
    readLE m (base + word off) size = readLE source (old + word off) size := by
  induction size with
  | zero => rfl
  | succ size ih =>
    rw [readLE, readLE, ih (by omega)]
    have byte := same (off + size) fits
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at byte
    rw [byte]

/-- An input copy preserves the transaction identifier bytes, output
index, script header, nil witness and sequence. -/
theorem Record.input (same : Record source m old base 96)
    (entry : TxRecord.InputAt source old script x) : TxRecord.InputAt m base script x := by
  obtain ⟨id, num, data, ptr, len, cap, seq⟩ := entry
  simp only [TxRecord.InputAt, TxRecord.ScriptAt, BitVec.add_assoc] at data ⊢
  refine ⟨fun k hk => (same k ?_).trans (id k hk), ?_, ⟨?_, ?_, ?_⟩,
    (same.read 64 8 (by decide)).trans ptr, (same.read 72 8 (by decide)).trans len,
    (same.read 80 8 (by decide)).trans cap, ?_⟩
  · rw [x.prevout.txid.property] at hk
    omega
  · exact (congrArg (BitVec.truncate 32) (same.read 32 4 (by decide))).trans num
  · exact (same.read 40 8 (by decide)).trans data.1
  · exact (same.read 48 8 (by decide)).trans data.2.1
  · exact (same.read 56 8 (by decide)).trans data.2.2
  exact (congrArg (BitVec.truncate 32) (same.read 88 4 (by decide))).trans seq

/-- An output copy preserves the amount and the entire script header. -/
theorem Record.output (same : Record source m old base 32)
    (entry : TxRecord.OutputAt source old script y) : TxRecord.OutputAt m base script y := by
  have amount := same.read 0 8 (by decide)
  simp only [word, BitVec.add_zero] at amount
  simp only [TxRecord.OutputAt, TxRecord.ScriptAt, BitVec.add_assoc] at entry ⊢
  exact ⟨amount.trans entry.1, (same.read 8 8 (by decide)).trans entry.2.1,
    (same.read 16 8 (by decide)).trans entry.2.2.1,
    (same.read 24 8 (by decide)).trans entry.2.2.2⟩

end BtcLean.Impl.ISA.Spend.TxCopy
