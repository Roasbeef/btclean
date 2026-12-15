import BtcLean.Impl.ISA.Spend.TxRead
import BtcLean.Impl.ISA.Spend.KeyHashCode

/-!
  # The legacy signing inputs in the btcd verifier

  Both targets pass the same Go receiver layout. The full signature
  supplies the pattern for FindAndDelete. The parser takes the shorter
  prefix, and the separate final byte selects the legacy hash type.

  Checked claims:
  * The program and full signature yield the exact P2PKH script code.
  * The transaction, selected input and method yield the legacy digest.
  * On a matching key hash, the independent Script verdict is precisely
    ECDSA verification over the memory-derived arguments.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyVerifier

open BtcLean.Script BtcLean.Script.Interpreter BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend.TxRead (slice)

variable {m : Memory} {base : Word} {body : TxBody} {i : Nat}
  {hash sig pub : List UInt8} {method : UInt8}

/-- The received verifier, its engine and each measured operand
represent the selected transaction and script data. -/
structure At (m : Memory) (base : Word) (body : TxBody) (i : Nat)
    (hash sig pub : List UInt8) (method : UInt8) : Prop where
  /-- The receiver contains a legacy verifier. -/
  tag : readLE m base 1 = 1
  /-- The engine embeds the stripped transaction and both tables. -/
  transaction : TxFixture.BodyAt m (readLE m (base + 8) 8 + 8) i body
  /-- The engine selected this input. -/
  selected : readLE m (readLE m (base + 8) 8 + 72) 8 = word i
  /-- The original signature includes the hash-type byte. -/
  signature : slice m (base + 16) = sig
  /-- The DER slice ends immediately before the hash type. -/
  encoding : slice m (base + 40) = sig.dropLast
  /-- The key is the second unlocking payload. -/
  key : slice m (base + 64) = pub
  /-- The script is the entire locking program. -/
  program : slice m (base + 88) = payToPubKeyHashScript hash
  /-- The hash type is stored in the low four bytes. -/
  hashType : (readLE m (base + 112) 4).truncate 32 = method.toBitVec.zeroExtend 32
  /-- The stored method is the signature's last byte. -/
  last : sig.getLast? = some method

/-- The shortened slice reads the prefix immediately preceding the
hash-type byte, including when that prefix is empty. -/
theorem readPrefix {ptr : Word}
    (addr : readLE m base 8 = ptr) (len : readLE m (base + 8) 8 = word sig.dropLast.length)
    (bound : sig.length < 2 ^ 64)
    (data : ∀ j (hj : j < sig.length), m (ptr + word j) = sig[j].toBitVec) :
    slice m base = sig.dropLast := by
  apply TxRead.readSlice addr len (by rw [List.length_dropLast]; omega)
  intro j hj
  rw [List.getElem_dropLast]
  exact data _ _

/-- Read the active script and remove the canonical full signature push. -/
def scriptCode (m : Memory) (base : Word) : List UInt8 :=
  findAndDelete (slice m (base + 88)) (pushEncoding (slice m (base + 16)))

/-- Compute the legacy signature digest from the receiver, including
the original input index and the entire 32-bit hash-type field. -/
def digest (m : Memory) (base : Word) : Hash256 :=
  let engine := readLE m (base + 8) 8
  Sighash.legacyBody (scriptCode m base) (TxRead.body m (engine + 8))
    (readLE m (engine + 72) 8).toNat (UInt32.ofBitVec ((readLE m (base + 112) 4).truncate 32))

/-- The script code removes the hash push exactly when its payload
is the full signature, including the hash-type byte. -/
theorem At.code (atCall : At m base body i hash sig pub method) (size : hash.length = 20) :
    scriptCode m base = keyHashCode hash sig := by
  rw [scriptCode, atCall.program, atCall.signature, findAndDelete_keyHashCode size]

/-- Reading the caller's verifier gives the exact legacy digest of
the selected transaction, including the SIGHASH_SINGLE exception. -/
theorem At.digest {tx : Tx} (atCall : At m base tx.body i hash sig pub method)
    (size : hash.length = 20) :
    digest m base = Sighash.legacy (keyHashCode hash sig) tx i method.toUInt32 := by
  have small : i < 2 ^ 64 := atCall.transaction.valid.trans tx.body.inputs.property
  simp only [LegacyVerifier.digest, atCall.code size, TxRead.readBody atCall.transaction,
    atCall.selected, atCall.hashType, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  rfl

/-- For the selected two-push spend with matching hash and clear
flags, verifying the two received slices against the receiver's
legacy digest gives the independent Script result. -/
theorem At.agrees {coins : List Coin} {input : TxIn} {coin : Coin} {tx : Tx}
    {signature key : Token}
    (atCall : At m base tx.body i hash signature.data key.data method)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    scriptCheck .none coins i tx =
      Ecdsa.verifyEncoded false (slice m (base + 64)) (slice m (base + 40))
        (LegacyVerifier.digest m base).bytes := by
  rw [scriptCheck_keyHash ordered selected spent unlock locking size,
    keyHashSignature_code size atCall.last, atCall.key, atCall.encoding, atCall.digest size]
  simp only [same, decide_true, Bool.true_and]

end BtcLean.Impl.ISA.Spend.LegacyVerifier
