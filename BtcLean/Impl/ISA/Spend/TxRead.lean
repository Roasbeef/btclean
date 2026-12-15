import BtcLean.Impl.ISA.ShaReply
import BtcLean.Impl.ISA.Spend.TxView

/-!
  # Reading the stripped transaction from the Go receiver

  The legacy signature hash reads the transaction body. Both Go
  targets use the same slice headers, pointer tables and records.
  The selected script may therefore be read in exactly the same way
  as the other unlocking scripts.

  Checked claims:
  * Each represented slice returns the full original script.
  * The eight header words and the two linked tables recover the body.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV BtcLean.Serialize
open BtcLean.Impl.ISA.Tokenizer (word)

namespace TxRead

/-- Read the bytes at the pointer and length of a 64-bit Go slice. -/
def slice (m : Memory) (base : Word) : List UInt8 :=
  ShaReply.argument m (readLE m base 8) (readLE m (base + 8) 8)

/-- The slice contains the specified bytes when its header and every
indexed byte agree with them. -/
theorem readSlice {m : Memory} {base ptr : Word} {bytes : List UInt8}
    (addr : readLE m base 8 = ptr) (len : readLE m (base + 8) 8 = word bytes.length)
    (bound : bytes.length < 2 ^ 64)
    (data : ∀ j (hj : j < bytes.length), m (ptr + word j) = bytes[j].toBitVec) :
    slice m base = bytes := by
  rw [slice, addr]
  exact ShaReply.reads len bound data

/-- Read the script at a slice header in a transaction record. -/
def script (m : Memory) (base : Word) : Script :=
  ⟨⟨slice m base, by
    simp only [slice, ShaReply.argument, List.length_ofFn]
    exact BitVec.isLt _⟩⟩

/-- Read an outpoint, unlocking script and sequence from one input. -/
def input (m : Memory) (base : Word) : TxIn :=
  ⟨⟨⟨ShaReply.argument m base 32, by simp [ShaReply.argument]⟩,
    UInt32.ofBitVec ((readLE m (base + 32) 4).truncate 32)⟩,
    script m (base + 40), UInt32.ofBitVec ((readLE m (base + 88) 4).truncate 32)⟩

/-- Read the amount and locking script from one output. -/
def output (m : Memory) (base : Word) : TxOut :=
  ⟨UInt64.ofBitVec (readLE m base 8), script m (base + 8)⟩

/-- Read all entries of a slice of pointers in their original order. -/
def table {α : Type} (m : Memory) (base : Word) (read : Memory → Word → α) :
    CountedList α :=
  ⟨List.ofFn fun j : Fin (readLE m (base + 8) 8).toNat =>
    read m (readLE m (readLE m base 8 + word (8 * j.val)) 8),
    by rw [List.length_ofFn]; exact BitVec.isLt _⟩

/-- Read the stripped transaction at the supplied header address. -/
def body (m : Memory) (base : Word) : TxBody :=
  ⟨UInt32.ofBitVec ((readLE m base 8).truncate 32), table m (base + 8) input,
    table m (base + 32) output, UInt32.ofBitVec ((readLE m (base + 56) 8).truncate 32)⟩

variable {m : Memory} {base ptr : Word}

private theorem script_eq {s : Script} (header : TxRecord.ScriptAt m base ptr s.code.val.length)
    (data : ∀ j (hj : j < s.code.val.length), m (ptr + word j) = s.code.val[j].toBitVec) :
    script m base = s :=
  congrArg Script.mk (Subtype.ext (readSlice header.1 header.2.1 s.code.property data))

private theorem input_eq {x : TxIn} (fields : TxRecord.InputAt m base ptr x)
    (data : ∀ j (hj : j < x.scriptSig.code.val.length),
      m (ptr + word j) = x.scriptSig.code.val[j].toBitVec) :
    input m base = x := by
  have id : ShaReply.argument m base 32 = x.prevout.txid.val :=
    ShaReply.reads (by rw [x.prevout.txid.property]; rfl)
      (by rw [x.prevout.txid.property]; decide) fields.1
  unfold input
  rw [fields.2.1, fields.2.2.2.2.2.2, script_eq fields.2.2.1 data]
  exact congrArg (fun hash => TxIn.mk ⟨hash, x.prevout.vout⟩ x.scriptSig x.sequence)
    (Subtype.ext id)

private theorem output_eq {x : TxOut} (fields : TxRecord.OutputAt m base ptr x)
    (data : ∀ j (hj : j < x.scriptPubKey.code.val.length),
      m (ptr + word j) = x.scriptPubKey.code.val[j].toBitVec) :
    output m base = x := by
  unfold output
  rw [fields.1, script_eq fields.2 data]

private theorem table_eq {α : Type} {read : Memory → Word → α} {xs : CountedList α}
    (header : TxRecord.ScriptAt m base ptr xs.val.length)
    (data : ∀ j (hj : j < xs.val.length),
      read m (readLE m (ptr + word (8 * j)) 8) = xs.val[j]) :
    table m base read = xs := by
  apply Subtype.ext
  apply List.ext_getElem
  · simp only [table, List.length_ofFn, header.2.1, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt xs.property]
  intro j _ hj
  simp only [table, List.getElem_ofFn, header.1, data j hj]

/-- Reading both linked record tables and the original header
reconstructs exactly the transaction body represented in memory. -/
theorem readBody {i : Nat} {tx : TxBody} (view : TxFixture.BodyAt m base i tx) :
    body m base = tx := by
  have ins : table m (base + 8) input = tx.inputs := by
    apply table_eq view.ins
    intro j hj
    obtain ⟨slot, fields, data⟩ := view.input j hj
    rw [slot]
    exact input_eq fields data
  have outs : table m (base + 32) output = tx.outputs := by
    apply table_eq view.outs
    intro j hj
    obtain ⟨slot, fields, data⟩ := view.output j hj
    rw [slot]
    exact output_eq fields data
  unfold body
  rw [ins, outs, view.version, view.lockTime]
  simp

end TxRead

end BtcLean.Impl.ISA.Spend
