import BtcLean.Impl.ISA.StackBlock
import BtcLean.Impl.ISA.Core.Bip143.OutputBytes
import BtcLean.Transaction.TxOut
import BtcLean.Script.Sighash.Common

/-!
  # One output record of Core's transaction

  SINGLE hashes the output with the same index as the signed input. The
  record holds the amount and the script object.

  Checked claims:
  * The serializer's bytes are the exact wire encoding of the output.
-/

namespace BtcLean.Impl.ISA.Core.Bip143

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.StackBlock
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash
open BtcLean.Serialize

variable {ok : Word → Prop} {z : Word × Nat} {sp : Word} {m heap : Memory}
  {os : List (Word × Nat)}

/-- One output record of the caller's transaction. The script object
follows the amount and has the inline or the external form. -/
structure OutputRow (ok : Word → Prop) (z : Word × Nat) (sp : Word) (m : Memory)
    (row data : Word) (out : TxOut) :
    Prop where
  /-- The record is a caller range. -/
  record : Foreign ok z sp row 40
  /-- It starts with the amount. -/
  value : readLE m row 8 = out.value.toBitVec
  /-- The script object has the inline or the external form. -/
  form : readLE m (row + 36#64) 4 = word out.scriptPubKey.code.val.length ∧
      out.scriptPubKey.code.val.length ≤ 28 ∧ row + 8#64 = data ∨
    readLE m (row + 36#64) 4 = word (out.scriptPubKey.code.val.length + 29) ∧
      readLE m (row + 8#64) 8 = data
  /-- The script length fits the object. -/
  small : out.scriptPubKey.code.val.length < 2 ^ 31
  /-- The script bytes are a caller range. -/
  payload : Foreign ok z sp data out.scriptPubKey.code.val.length
  /-- They are the script. -/
  script : ShaReply.argument m data (word out.scriptPubKey.code.val.length) =
    out.scriptPubKey.code.val

/-- The record survives every write in the block. -/
theorem OutputRow.after {os : List (Word × Nat)} {heap : Memory} {row data : Word} {out : TxOut}
    (h : OutputRow ok z sp m row data out) (keep : Changes (spots sp os) m heap)
    (fit : Within z os) :
    OutputRow ok z sp heap row data out := by
  have size := h.record.field 36 4 (by decide)
  have lead := h.record.field 8 8 (by decide)
  have first := h.record.head 8 (by decide)
  have len : (word out.scriptPubKey.code.val.length).toNat = out.scriptPubKey.code.val.length := by
    have := h.small
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨h.record, (first.keep keep fit).trans h.value, ?_, h.small, h.payload, ?_⟩
  · rw [size.keep keep fit, lead.keep keep fit]
    exact h.form
  · refine (keep.argument ?_).trans h.script
    rw [len]
    exact h.payload.2.clear fit

/-- The prevector header gives the length and first byte of the script. -/
theorem OutputRow.decode {row data : Word} {out : TxOut} (h : OutputRow ok z sp m row data out) :
    scriptLength m (row + 8#64) = out.scriptPubKey.code.val.length ∧
      scriptData m (row + 8#64) = data := by
  have small := h.small
  have len (n : Nat) (lt : n < 2 ^ 32) : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have at_ : row + 8#64 + 28 = row + 36#64 := by rw [BitVec.add_assoc]; rfl
  unfold scriptLength scriptData
  rw [at_]
  rcases h.form with ⟨size, inline, eq⟩ | ⟨size, ptr⟩
  · rw [size, len _ (by omega)]
    simp only [inline, ↓reduceIte, eq, and_self]
  · rw [size, len _ (by omega)]
    simp only [show ¬out.scriptPubKey.code.val.length + 29 ≤ 28 by omega, ↓reduceIte, ptr]
    exact ⟨by omega, trivial⟩

/-- The serializer's bytes are the wire encoding of the output. -/
theorem OutputRow.encode {row data : Word} {out : TxOut} (h : OutputRow ok z sp m row data out) :
    outputBytes m (readLE m row 8) (row + 8#64) = Codec.encode out := by
  obtain ⟨len, ptr⟩ := h.decode
  unfold outputBytes
  rw [len, ptr, h.script, h.value]
  change _ = Codec.encode out.value ++ Codec.encode out.scriptPubKey
  rw [List.append_assoc]
  congr 1
  exact Script.Sighash.serializeScriptCode_eq_encode out.scriptPubKey

end BtcLean.Impl.ISA.Core.Bip143
