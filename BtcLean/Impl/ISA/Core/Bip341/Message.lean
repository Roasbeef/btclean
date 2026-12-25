import BtcLean.Script.Sighash.Taproot

/-!
  # The message of Core's Taproot signature hash

  SignatureHashSchnorr starts from a context that already holds the tag
  prefix. It then writes one field after another. This module names the
  fields in the order of the code.

  Checked claims:
  * The hash of the prefix and the fields is the reference signature hash.
-/

namespace BtcLean.Impl.ISA.Core.Bip341

open BtcLean.Script.Sighash
open BtcLean.Script.Sighash.Taproot
open BtcLean.Serialize

/-- The 64 bytes that a tagged hash context has already absorbed. -/
def tagPrefix (tag : String) : List UInt8 :=
  Sha256.sha256 tag.toUTF8.toList ++ Sha256.sha256 tag.toUTF8.toList

/-- The prefix is one block. -/
theorem tagPrefix_length (tag : String) : (tagPrefix tag).length = 64 := by
  simp [tagPrefix, Sha256.sha256_length]

/-- The epoch byte, the hash type, the version and the lock time. -/
def header (body : TxBody) (kind : UInt8) : List UInt8 :=
  [0] ++ [kind] ++ Codec.encode body.version ++ Codec.encode body.lockTime

/-- The hashes over all inputs. -/
def everyInput (body : TxBody) (outs : List TxOut) (kind : UInt8) : List UInt8 :=
  if anyoneCanPay kind then [] else
    shaPrevouts (inputCommitments body) ++ shaAmounts outs ++ shaScriptPubKeys outs ++
      shaSequences (inputCommitments body)

/-- The hash over all outputs. -/
def everyOutput (body : TxBody) (kind : UInt8) : List UInt8 :=
  if isNone kind || isSingle kind then [] else shaOutputs body.outputs.val

/-- The spend type. -/
def spendType (annex : Option (List UInt8)) (ext : Option ScriptPathExtension) : UInt8 :=
  (if ext.isSome then 1 else 0) * 2 + (if annex.isSome then 1 else 0)

/-- The data of the signed input. -/
def signedInput (input : TxIn) (out : TxOut) (kind : UInt8) (i : Nat) : List UInt8 :=
  if anyoneCanPay kind then
    input.prevout.txid.bytes ++ Codec.encode input.prevout.vout ++ Codec.encode out ++
      Codec.encode input.sequence
  else Codec.encode (UInt32.ofNat i)

/-- The hash of the annex. -/
def annexHash (annex : Option (List UInt8)) : List UInt8 :=
  match annex with
  | some a => shaAnnex a
  | none => []

/-- The hash of the output with the index of the signed input. -/
def singleOutput (body : TxBody) (kind : UInt8) (i : Nat) : List UInt8 :=
  if isSingle kind then shaSingleOutput body.outputs.val i else []

/-- The fields that BIP342 adds. -/
def extension (ext : Option ScriptPathExtension) : List UInt8 :=
  match ext with
  | some e => e.encode
  | none => []

/-- All fields in the order of the code. -/
def message (body : TxBody) (outs : List TxOut) (i : Nat) (input : TxIn) (out : TxOut)
    (kind : UInt8) (annex : Option (List UInt8)) (ext : Option ScriptPathExtension) :
    List UInt8 :=
  header body kind ++ everyInput body outs kind ++ everyOutput body kind ++
    [spendType annex ext] ++ signedInput input out kind i ++ annexHash annex ++
    singleOutput body kind i ++ extension ext

/-- The hash of the prefix and all fields is the reference signature hash. -/
theorem taproot_message {tx : Tx} {outs : List TxOut} {i : Nat} {kind : UInt8} {input : TxIn}
    {out : TxOut} (annex : Option (List UInt8)) (ext : Option ScriptPathExtension)
    (defined : MessageDefined tx.body outs i kind) (signed : tx.body.inputs.val[i]? = some input)
    (spent : outs[i]? = some out) :
    (taproot outs tx i kind annex ext).map Hash256.bytes = some (Sha256.sha256
      (tagPrefix "TapSighash" ++ message tx.body outs i input out kind annex ext)) := by
  have entry : (inputCommitments tx.body)[i]? = some (input.prevout, input.sequence) := by
    rw [inputCommitments_getElem?, signed]
    rfl
  rw [taproot_eq_some annex ext defined entry spent, Secp256k1.taggedHash]
  have point : Codec.encode input.prevout =
      input.prevout.txid.bytes ++ Codec.encode input.prevout.vout := rfl
  have whole : Codec.encode out = Codec.encode out.value ++ Codec.encode out.scriptPubKey := rfl
  simp only [message, header, everyInput, everyOutput, spendType, signedInput, annexHash,
    singleOutput, extension, sigMsgFields, tagPrefix, point, whole, List.append_assoc,
    List.cons_append, List.nil_append]
  rfl

end BtcLean.Impl.ISA.Core.Bip341
