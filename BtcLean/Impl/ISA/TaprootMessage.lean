import BtcLean.Impl.ISA.SerializerWord
import BtcLean.Impl.ISA.TaprootGiven
import BtcLean.Impl.ISA.TaprootOptions

/-!
  # The message of the btcd BIP341 signature hash

  calcTaprootSignatureHashRaw appends one piece after another to a buffer.
  This module names the facts about its inputs and the pieces. Nothing here
  depends on the architecture.

  Checked claims:
  * The pieces in the order of the code are the reference preimage.
  * The hash type tests of the code are the tests of the reference.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension inputCommitments inputCommitments_getElem?)
open BtcLean.Script.Sighash.Taproot BtcLean.Serialize

/-- The inputs of one run after the options are known. -/
structure Inputs (p : Permissions) (I : Word → Prop) (m : Memory) (v : Args) (kind : UInt8)
    (i : Nat) (outs : List TxOut) (q : Word) (annex : Option (List UInt8))
    (ext : Option ScriptPathExtension) (most : Nat) : Prop extends
    Given p I m v kind i outs most where
  /-- BIP341 defines the hash type. -/
  valid : isValidHashType kind = true
  /-- The options. -/
  options : OptionsAt (fun x => p.readable x ∧ I x) m q annex ext

/-- The record of the signed input. -/
def row (m : Memory) (v : Args) (i : Nat) : Word := TxRead.entry m (v.tx + 8) i

/-- The record of the output at the index of the signed input. -/
def outRow (m : Memory) (v : Args) (i : Nat) : Word := TxRead.entry m (v.tx + 32) i

/-! ## The pieces -/

/-- The epoch byte, the hash type, the version and the lock time. -/
def opening (m : Memory) (v : Args) (kind : UInt8) : List UInt8 :=
  [0, kind] ++ ShaReply.argument m v.tx 4 ++ ShaReply.argument m (v.tx + 56) 4

/-- The hashes over all inputs. -/
def everyPart (m : Memory) (v : Args) (kind : UInt8) (outs : List TxOut) : List UInt8 :=
  if anyoneCanPay kind then [] else
    shaPrevouts (inputCommitments (TxRead.body m v.tx)) ++ shaAmounts outs ++
      shaScriptPubKeys outs ++ shaSequences (inputCommitments (TxRead.body m v.tx))

/-- The hash over all outputs. -/
def outputsPart (m : Memory) (v : Args) (kind : UInt8) : List UInt8 :=
  if isNone kind || isSingle kind then [] else shaOutputs (TxRead.body m v.tx).outputs.val

/-- The spend type. -/
def spendType (annex : Option (List UInt8)) (ext : Option ScriptPathExtension) : UInt8 :=
  (if ext.isSome then 1 else 0) * 2 + (if annex.isSome then 1 else 0)

/-- The data of the signed input. -/
def inputPart (m : Memory) (v : Args) (kind : UInt8) (i : Nat) : List UInt8 :=
  if anyoneCanPay kind then
    ShaReply.argument m (row m v i) 36 ++
      Codec.encode (TxRead.output m (readLE m (slot v i) 8)) ++
      ShaReply.argument m (row m v i + 88) 4
  else Codec.encode (UInt32.ofNat i)

/-- The hash of the annex. -/
def annexPart (annex : Option (List UInt8)) : List UInt8 :=
  match annex with
  | some a => shaAnnex a
  | none => []

/-- The hash of the output at the index. -/
def singlePart (m : Memory) (v : Args) (kind : UInt8) (i : Nat) : List UInt8 :=
  if isSingle kind then Sha256.sha256 (Codec.encode (TxRead.output m (outRow m v i))) else []

/-- The BIP342 extension. -/
def extPart (ext : Option ScriptPathExtension) : List UInt8 :=
  match ext with
  | some e => e.encode
  | none => []

/-- The whole message in the order of the code. -/
def message (m : Memory) (v : Args) (kind : UInt8) (i : Nat) (outs : List TxOut)
    (annex : Option (List UInt8)) (ext : Option ScriptPathExtension) : List UInt8 :=
  opening m v kind ++ everyPart m v kind outs ++ outputsPart m v kind ++ [spendType annex ext] ++
    inputPart m v kind i ++ annexPart annex ++ singlePart m v kind i ++ extPart ext

variable {p : Permissions} {I : Word → Prop} {m : Memory} {v : Args} {kind : UInt8} {i most : Nat}
  {outs : List TxOut} {q a : Word} {annex : Option (List UInt8)}
  {ext : Option ScriptPathExtension}

/-- The four bytes at an address are the encoding of the integer there. -/
theorem four (a : Word) :
    ShaReply.argument m a 4 = Codec.encode (UInt32.ofBitVec ((readLE m a 8).truncate 32)) := by
  refine SerializerWord.read32 ?_
  change BitVec.truncate 32 (readLE m a 4) = BitVec.truncate 32 (readLE m a 8)
  simp only [readLE]
  bv_decide

/-- The first 36 bytes of an input record are its outpoint. -/
theorem outpoint (a : Word) :
    ShaReply.argument m a 36 = Codec.encode (TxRead.input m a).prevout := by
  have split : ShaReply.argument m a 36 =
      ShaReply.argument m a 32 ++ ShaReply.argument m (a + 32) 4 := by
    apply List.ext_getElem
    · simp [ShaReply.argument]
    intro j hj hk
    have lt : j < 36 := by simpa [ShaReply.argument] using hj
    simp only [ShaReply.argument, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    change _ = if h : j < 32 then _ else _
    split
    · rfl
    change UInt8.ofBitVec (m (a + word j)) = UInt8.ofBitVec (m (a + 32 + word (j - 32)))
    rw [BitVec.add_assoc, show (32 : Word) + word (j - 32) = word j from
      (BitVec.ofNat_add 32 (j - 32)).symm.trans (congrArg (BitVec.ofNat 64) (by omega))]
  rw [split]
  change _ = ShaReply.argument m a 32 ++
    Codec.encode (UInt32.ofBitVec ((readLE m (a + 32) 4).truncate 32))
  congr 1
  exact SerializerWord.read32 rfl

/-- The pieces are the reference preimage. -/
theorem Inputs.whole (h : Inputs p I m v kind i outs q annex ext most) {tx : Tx}
    (body : tx.body = TxRead.body m v.tx)
    (fits : isSingle kind = true → i < TxRead.count m (v.tx + 32)) :
    preimage tx i outs kind annex ext = some (message m v kind i outs annex ext) := by
  have size : i < (TxRead.body m v.tx).inputs.val.length := by
    rw [TxRead.body_inputs]
    exact h.index.2
  have entry : (inputCommitments tx.body)[i]? = some ((TxRead.input m (row m v i)).prevout,
      (TxRead.input m (row m v i)).sequence) := by
    rw [body, inputCommitments_getElem?, List.getElem?_eq_getElem size, Option.map_some]
    exact congrArg (fun x : TxIn => some (x.prevout, x.sequence)) (TxRead.table_get _)
  have defined : MessageDefined tx.body outs i kind := by
    refine ⟨h.valid, by rw [body, h.spent, TxRead.body_inputs], fun one => ?_⟩
    rw [body, TxRead.body_outputs]
    exact fits one
  obtain ⟨out, at_⟩ : ∃ out, outs[i]? = some out :=
    ⟨_, List.getElem?_eq_getElem (h.spent ▸ h.index.2)⟩
  unfold preimage
  rw [sigMsg_eq_some _ _ defined entry at_, Option.map_some, body]
  have version : ShaReply.argument m v.tx 4 = Codec.encode (TxRead.body m v.tx).version :=
    four _
  have lock : ShaReply.argument m (v.tx + 56) 4 = Codec.encode (TxRead.body m v.tx).lockTime :=
    four _
  have last : (if isSingle kind then shaSingleOutput (TxRead.body m v.tx).outputs.val i else []) =
      singlePart m v kind i := by
    unfold singlePart
    split
    · rename_i one
      have lt : i < (TxRead.body m v.tx).outputs.val.length := by
        rw [TxRead.body_outputs]
        exact fits one
      rw [shaSingleOutput, List.getElem?_eq_getElem lt]
      exact congrArg (fun x : TxOut => Sha256.sha256 (Codec.encode x)) (TxRead.table_get _)
    rfl
  have data : (if anyoneCanPay kind then
      Codec.encode (TxRead.input m (row m v i)).prevout ++ Codec.encode out.value ++
        Codec.encode out.scriptPubKey ++ Codec.encode (TxRead.input m (row m v i)).sequence
      else Codec.encode (UInt32.ofNat i)) = inputPart m v kind i := by
    unfold inputPart
    split
    · rename_i any
      have same := (h.prev any).2.2.2.2.2.2.2.2.2.1
      rw [at_] at same
      obtain rfl := Option.some.inj same
      have seq : ShaReply.argument m (row m v i + 88) 4 =
          Codec.encode (TxRead.input m (row m v i)).sequence := by
        exact SerializerWord.read32 rfl
      rw [outpoint, seq, List.append_assoc (Codec.encode _) (Codec.encode _) (Codec.encode _)]
      rfl
    rfl
  simp only [sigMsgFields, ← version, ← lock, last, data]
  refine congrArg some ?_
  have one : (if ext.isSome then (1 : UInt8) else 0) * 2 + (if annex.isSome then 1 else 0) =
      spendType annex ext := rfl
  rw [one]
  simp only [message, opening, everyPart, outputsPart, List.cons_append, List.nil_append,
    List.append_assoc]
  rfl

end BtcLean.Impl.ISA.Taproot
