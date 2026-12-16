import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterInputVout
import BtcLean.Impl.ISA.Core.LegacyRecordPoint

/-!
  # The two RV64 outpoint writes for an active input

  Both requests use the original record. The first streams the
  transaction ID in place. The second streams the output number
  from a four-byte stack copy.

  Checked claims:
  * Each pair of writes advances the preimage by 36 bytes.
  * The loop registers and input slots survive every allowed reply.
  * The resulting bytes agree with the independently signed body.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
variable {tx : Tx} {coin : Coin} {input : TxIn}


variable {P Q : State → Prop}

/-- Append the two fields of the original outpoint in wire order. -/
def pointBytes (bytes : List UInt8) (x : TxIn) : List UInt8 :=
  bytes ++ x.prevout.txid.bytes ++ Codec.encode x.prevout.vout

/-- The two measured requests add 36 bytes to the signing prefix. -/
theorem pointBytes_length (bytes : List UInt8) (x : TxIn) :
    (pointBytes bytes x).length = bytes.length + 36 := by
  simp only [pointBytes, List.length_append, x.prevout.txid.property,
    show (Codec.encode x.prevout.vout).length = 4 from rfl]

/-- The transaction ID and output number arrive at consecutive write
sites, with each continuation quantified over every permitted reply. -/
def PointThrough (bytes : List UInt8) (x : TxIn) (s : State) (next : State → Prop) : Prop :=
  WriteThrough bytes x.prevout.txid.bytes (coreRV64SignatureHashBase + 572) s fun mid =>
    WriteThrough (bytes ++ x.prevout.txid.bytes) (Codec.encode x.prevout.vout)
      (coreRV64SignatureHashBase + 588) mid next

/-- Extending a continuation preserves both requests and their returns. -/
theorem PointThrough.extend (h : PointThrough bytes input s P)
    (step : ∀ {out}, P out → Q out) : PointThrough bytes input s Q :=
  WriteThrough.extend h fun pair => pair.extend step

/-- From any active row the loaded pair of calls reaches the script
test with the original outpoint appended to the modified inputs. -/
theorem InputCursor.writePoint (size : hash.length = 20)
    (h : InputCursor entry tx.body i j (inputBytes tx.body i j hash signature size) s)
    (image : ImageAt (supplied := caller tx i coin) hash entry.mem)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (active : j < tx.body.inputs.val.length) (pc : s.pc = coreRV64SignatureHashBase + 312) :
    let first := inputBytes tx.body i j hash signature size
    let x := tx.body.inputs.val[j]
    PointThrough first x s fun out => out.pc = coreRV64SignatureHashBase + 588 ∧
      InputCursor entry tx.body i j (pointBytes first x) out := by
  intro first x
  have fits := inputBytes_fit (i := i) (j := j) (signature := signature) limits size
  apply (h.writeTxid image size limits selected active pc (by omega)).extend
  rintro mid ⟨back, addr, cursor⟩
  exact cursor.writeVout image size limits selected active back addr (by
    rw [List.length_append, tx.body.inputs.val[j].prevout.txid.property]
    omega)

/-- At the comparison the SHA receiver contains the prefix of the
real method-one preimage through this input's output number. -/
theorem point_prefix (size : hash.length = 20)
    (valid : i < body.inputs.val.length) (active : j < body.inputs.val.length)
    (h : InputCursor entry body i j
      (pointBytes (inputBytes body i j hash signature size) body.inputs.val[j]) s) :
    Core.Sha.Buffered s.mem context
      ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) body i 1).take
        ((inputBytes body i j hash signature size).length + 36)) := by
  rw [← pointBytes_length _ body.inputs.val[j], pointBytes, inputBytes,
    Core.Legacy.recordPoint_take valid size active]
  exact h.stream

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
