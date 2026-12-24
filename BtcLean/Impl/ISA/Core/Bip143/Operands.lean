import BtcLean.Impl.ISA.StackBlock
import BtcLean.Impl.ISA.Core.Storage
import BtcLean.Impl.ISA.SerializerAmount
import BtcLean.Script.Sighash.WitnessV0

/-!
  # The caller's objects in a call of Core's SignatureHash

  The routine reads the transaction, the signed input, the script code
  and the amount through pointers. The layout is the same on both
  machines. All of the objects lie outside the routine's stack block.

  Checked claims:
  * Every caller value survives all writes in the stack block.
-/

namespace BtcLean.Impl.ISA.Core.Bip143

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.StackBlock
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash
open BtcLean.Serialize

variable {ok : Word → Prop} {z : Word × Nat} {sp : Word} {m heap : Memory}
  {os : List (Word × Nat)}

/-- The caller's transaction, script and amount as the routine reads them.
The script has either storage form. -/
structure Operands (ok : Word → Prop) (z : Word × Nat) (sp : Word) (m : Memory)
    (tx row script data amt : Word) (i : Nat) (body : TxBody) (input : TxIn)
    (code : List UInt8) (amount : UInt64) : Prop where
  /-- The transaction header is a caller range. -/
  header : Foreign ok z sp tx 56
  /-- The version is at offset 48. -/
  version : (readLE m (tx + 48#64) 4).truncate 32 = body.version.toBitVec
  /-- The lock time is at offset 52. -/
  lockTime : (readLE m (tx + 52#64) 4).truncate 32 = body.lockTime.toBitVec
  /-- The input vector starts at the first header word. -/
  rows : readLE m tx 8 + word (104 * i) = row
  /-- The signed input is in the transaction. -/
  signed : body.inputs.val[i]? = some input
  /-- The input record is a caller range. -/
  record : Foreign ok z sp row 76
  /-- The outpoint hash is at the start of the record. -/
  txid : ShaReply.argument m row 32#64 = input.prevout.txid.bytes
  /-- The output number follows it. -/
  vout : (readLE m (row + 32#64) 4).truncate 32 = input.prevout.vout.toBitVec
  /-- The sequence is at offset 72. -/
  sequence : (readLE m (row + 72#64) 4).truncate 32 = input.sequence.toBitVec
  /-- The script object is a caller range. -/
  object : Foreign ok z sp script 32
  /-- The object has the inline or the external form. -/
  form : Core.Storage m script data code.length
  /-- The script length fits the object. -/
  small : code.length < 2 ^ 31
  /-- The script bytes are a caller range. -/
  payload : Foreign ok z sp data code.length
  /-- They are the script code. -/
  script : ShaReply.argument m data (word code.length) = code
  /-- The amount is a caller range. -/
  money : Foreign ok z sp amt 8
  /-- It holds the spent amount. -/
  amount : readLE m amt 8 = amount.toBitVec

/-- The caller's values survive every write in the block. -/
theorem Operands.after {tx row script data amt : Word} {i : Nat} {body : TxBody} {input : TxIn}
    {code : List UInt8} {amount : UInt64} {heap : Memory}
    (h : Operands ok z sp m tx row script data amt i body input code amount)
    (keep : Changes (spots sp os) m heap) (fit : Within z os) :
    Operands ok z sp heap tx row script data amt i body input code amount := by
  have same {a : Word} {n : Nat} (away : Foreign ok z sp a n) : readLE heap a n = readLE m a n :=
    keep.read (away.2.clear fit)
  have copy {a len : Word} (away : Foreign ok z sp a len.toNat) :
      ShaReply.argument heap a len = ShaReply.argument m a len :=
    keep.argument (away.2.clear fit)
  have len : (word code.length).toNat = code.length := by
    have := h.small
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have size := same (h.object.field 28 4 (by decide))
  have lead := same (h.object.head 8 (by decide))
  exact { h with
    version := same (h.header.field 48 4 (by decide)) ▸ h.version
    lockTime := same (h.header.field 52 4 (by decide)) ▸ h.lockTime
    rows := same (h.header.head 8 (by decide)) ▸ h.rows
    txid := (copy (h.record.head 32 (by decide))).trans h.txid
    vout := same (h.record.field 32 4 (by decide)) ▸ h.vout
    sequence := same (h.record.field 72 4 (by decide)) ▸ h.sequence
    form := by
      unfold Core.Storage
      rw [show script + 28 = script + 28#64 from rfl, size, lead]
      exact h.form
    script := (copy (by rw [len]; exact h.payload)).trans h.script
    amount := (same h.money).trans h.amount }

end BtcLean.Impl.ISA.Core.Bip143
