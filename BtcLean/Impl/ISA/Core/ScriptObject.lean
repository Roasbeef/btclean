import BtcLean.Impl.ISA.Core.Bip143.Operands

/-!
  # A script object that a routine reads

  Core stores up to 28 script bytes in the object itself. A longer script
  has a pointer to its bytes and a size with a bias of 29.

  Checked claims:
  * The object and its bytes survive every write in the stack block.
  * The operands of the BIP143 path contain such an object.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.StackBlock
open BtcLean.Impl.ISA.Tokenizer (word)

variable {ok : Word → Prop} {z : Word × Nat} {sp script data : Word} {m heap : Memory}
  {os : List (Word × Nat)} {code : List UInt8}

/-- A script object with its bytes, outside the stack block of the reader. -/
structure ScriptObject (ok : Word → Prop) (z : Word × Nat) (sp : Word) (m : Memory)
    (script data : Word) (code : List UInt8) : Prop where
  /-- The object is a caller range. -/
  object : Foreign ok z sp script 32
  /-- The object has the inline or the external form. -/
  form : Core.Storage m script data code.length
  /-- The script length fits the object. -/
  small : code.length < 2 ^ 31
  /-- The script bytes are a caller range. -/
  payload : Foreign ok z sp data code.length
  /-- They are the script. -/
  bytes : ShaReply.argument m data (word code.length) = code

/-- The object survives every write in the block. -/
theorem ScriptObject.after (h : ScriptObject ok z sp m script data code)
    (keep : Changes (spots sp os) m heap) (fit : Within z os) :
    ScriptObject ok z sp heap script data code := by
  have len : (word code.length).toNat = code.length := by
    have := h.small
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have size := (h.object.field 28 4 (by decide)).keep keep fit
  have lead := (h.object.head 8 (by decide)).keep keep fit
  refine { h with
    form := ?_
    bytes := (keep.argument (by rw [len]; exact h.payload.2.clear fit)).trans h.bytes }
  unfold Core.Storage
  rw [show script + 28 = script + 28#64 from rfl, size, lead]
  exact h.form

/-- The script object among the operands of a BIP143 call. -/
theorem Bip143.Operands.scriptObject {tx row amt : Word} {i : Nat} {body : TxBody} {input : TxIn}
    {amount : UInt64} (h : Operands ok z sp m tx row script data amt i body input code amount) :
    ScriptObject ok z sp m script data code :=
  ⟨h.object, h.form, h.small, h.payload, h.script⟩

end BtcLean.Impl.ISA.Core
