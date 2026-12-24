import BtcLean.Impl.ISA.X86.WitnessHashFrame
import BtcLean.Impl.ISA.SerializerAmount
import BtcLean.Impl.ISA.Core.Storage
import BtcLean.Script.Sighash.WitnessV0

/-!
  # The caller's objects in an x86-64 SignatureHash call

  The routine reads the transaction, the signed input, the script code
  and the amount through pointers. All of them lie outside its stack
  block, so its own writes cannot change them.

  Checked claims:
  * Every caller value survives all writes in the stack block.
-/

namespace BtcLean.Impl.ISA.X86.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Sighash
open BtcLean.Serialize

set_option maxRecDepth 65536

variable {p : Permissions} {sp : Word} {m : Memory} {os : List (Word × Nat)}

/-- A caller range that can be read and lies outside the stack block. -/
def Foreign (p : Permissions) (sp a : Word) (n : Nat) : Prop :=
  UserSpan p.readable a n ∧ Away sp a n

/-- Part of a caller range is a caller range. -/
theorem Foreign.field {a : Word} {n : Nat} (h : Foreign p sp a n) (o k : Nat)
    (fits : o + k ≤ n) : Foreign p sp (a + BitVec.ofNat 64 o) k :=
  ⟨h.1.field o k fits, DisjointRead.field h.2 o k fits⟩

/-- The start of a caller range. -/
theorem Foreign.head {a : Word} {n : Nat} (h : Foreign p sp a n) (k : Nat) (fits : k ≤ n) :
    Foreign p sp a k := by
  simpa using h.field 0 k (by omega)

/-- The caller's transaction, script and amount as the routine reads them.
The script has either storage form. -/
structure Operands (p : Permissions) (sp : Word) (m : Memory) (tx row script data amt : Word)
    (i : Nat) (body : TxBody) (input : TxIn) (code : List UInt8) (amount : UInt64) :
    Prop where
  /-- The transaction header is a caller range. -/
  header : Foreign p sp tx 56
  /-- The version is at offset 48. -/
  version : (readLE m (tx + 48#64) 4).truncate 32 = body.version.toBitVec
  /-- The lock time is at offset 52. -/
  lockTime : (readLE m (tx + 52#64) 4).truncate 32 = body.lockTime.toBitVec
  /-- The input vector starts at the first header word. -/
  rows : readLE m tx 8 + word (104 * i) = row
  /-- The signed input is in the transaction. -/
  signed : body.inputs.val[i]? = some input
  /-- The input record is a caller range. -/
  record : Foreign p sp row 76
  /-- The outpoint hash is at the start of the record. -/
  txid : ShaReply.argument m row 32#64 = input.prevout.txid.bytes
  /-- The output number follows it. -/
  vout : (readLE m (row + 32#64) 4).truncate 32 = input.prevout.vout.toBitVec
  /-- The sequence is at offset 72. -/
  sequence : (readLE m (row + 72#64) 4).truncate 32 = input.sequence.toBitVec
  /-- The script object is a caller range. -/
  object : Foreign p sp script 32
  /-- The object has the inline or the external form. -/
  form : Core.Storage m script data code.length
  /-- The script length fits the object. -/
  small : code.length < 2 ^ 31
  /-- The script bytes are a caller range. -/
  payload : Foreign p sp data code.length
  /-- They are the script code. -/
  script : ShaReply.argument m data (word code.length) = code
  /-- The amount is a caller range. -/
  money : Foreign p sp amt 8
  /-- It holds the spent amount. -/
  amount : readLE m amt 8 = amount.toBitVec

/-- The caller's values survive every write in the block. -/
theorem Operands.after {tx row script data amt : Word} {i : Nat} {body : TxBody} {input : TxIn}
    {code : List UInt8} {amount : UInt64} {heap : Memory}
    (h : Operands p sp m tx row script data amt i body input code amount)
    (keep : Changes (spots sp os) m heap) (fit : Within os) :
    Operands p sp heap tx row script data amt i body input code amount := by
  have same {a : Word} {n : Nat} (away : Foreign p sp a n) : readLE heap a n = readLE m a n :=
    keep.read (away.2.clear fit)
  have copy {a len : Word} (away : Foreign p sp a len.toNat) :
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

/-- A caller range survives every write in the block. -/
theorem Foreign.keep {os : List (Word × Nat)} {heap : Memory} {a : Word} {n : Nat}
    (h : Foreign p sp a n) (keep : Changes (spots sp os) m heap) (fit : Within os) :
    readLE heap a n = readLE m a n :=
  keep.read (h.2.clear fit)

end BtcLean.Impl.ISA.X86.Eval.WitnessHash
