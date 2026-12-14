import BtcLean.Impl.ISA.Spend.KeyHashVerdict

/-!
  # The exact legacy P2PKH script code

  Legacy CHECKSIG removes the canonical push of the whole signature,
  including its hash-type byte. The key hash is the only pushed item in
  the locking script. Its payload never supplies a token boundary.

  Checked claims:
  * A push of 25 or more bytes cannot occur in the 25-byte script.
  * A signature equal to the key hash removes the entire 21-byte push.
  * Every other signature leaves the script unchanged.
  * The selected input uses that code and the final hash-type byte.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter BtcLean.Secp256k1

variable {hash sig : List UInt8}

/-- The legacy script code omits the hash push when its payload
equals the full signature, and keeps the other four opcodes. -/
def keyHashCode (hash sig : List UInt8) : List UInt8 :=
  if sig = hash then [0x76, 0xa9, 0x88, 0xac] else payToPubKeyHashScript hash

/-- A signature of at least 25 bytes has a canonical push longer
than the entire locking script, including in every PUSHDATA case. -/
theorem findAndDelete_keyHashCode_long (size : hash.length = 20) (long : 25 ≤ sig.length) :
    findAndDelete (payToPubKeyHashScript hash) (pushEncoding sig) =
      payToPubKeyHashScript hash := by
  rw [findAndDelete_eq_sighash_findAndDelete]
  apply Sighash.findAndDelete_of_not_infix
  intro occurs
  have le := occurs.length_le
  rw [keyHashLength size] at le
  have longer : sig.length < (pushEncoding sig).length := by
    unfold pushEncoding
    dsimp only
    split_ifs <;> simp only [List.length_cons] <;> omega
  omega

/-- Deleting the canonical push of the key hash leaves DUP, HASH160,
EQUALVERIFY and CHECKSIG in order. -/
theorem findAndDelete_keyHashCode_self (size : hash.length = 20) :
    findAndDelete (payToPubKeyHashScript hash) (pushEncoding hash) =
      [0x76, 0xa9, 0x88, 0xac] := by
  have small : hash.length ≤ 75 := by omega
  have enc : pushEncoding hash = 0x14 :: hash := by
    rw [pushEncoding_of_length_le small, size]
    rfl
  have cut : Sighash.findAndDeleteFrom (0x14 :: hash) ((0x14 :: hash) ++ [0x88, 0xac]) =
      [0x88, 0xac] := by
    rw [List.cons_append, Sighash.findAndDeleteFrom,
      ite_eq_left ⟨by simp, ⟨[0x88, 0xac], rfl⟩⟩, ← List.cons_append, List.drop_left]
    apply Sighash.findAndDeleteFrom_of_not_infix
    right
    intro occurs
    have le := occurs.length_le
    simp [size] at le
  rw [findAndDelete_eq_sighash_findAndDelete, Sighash.findAndDelete, keyHashEncoding size]
  change Sighash.findAndDeleteFrom _ (0x76 :: ([] ++ (0xa9 :: ([] ++
    ((0x14 :: hash) ++ [0x88, 0xac]))))) = _
  rw [Sighash.findAndDeleteFrom_token_append (Token.read_of_lt (by decide) [])
      (not_pushEncoding_prefix_of_lt small (by decide) _),
    Sighash.findAndDeleteFrom_token_append (Token.read_of_lt (by decide) [])
      (not_pushEncoding_prefix_of_lt small (by decide) _), enc, cut]
  rfl

/-- FindAndDelete has exactly two results on a 20-byte key-hash
script, for arbitrary signature bytes and any unlocking push encoding. -/
theorem findAndDelete_keyHashCode (size : hash.length = 20) :
    findAndDelete (payToPubKeyHashScript hash) (pushEncoding sig) = keyHashCode hash sig := by
  unfold keyHashCode
  split
  · subst sig
    exact findAndDelete_keyHashCode_self size
  · rename_i different
    by_cases short : sig.length ≤ 75
    · exact findAndDelete_keyHashScript size short different
    · exact findAndDelete_keyHashCode_long size (by omega)

/-- The legacy script code contains four bytes for an exact match
and 25 bytes otherwise. -/
theorem keyHashCode_length (size : hash.length = 20) :
    (keyHashCode hash sig).length = if sig = hash then 4 else 25 := by
  unfold keyHashCode
  split
  · rfl
  · exact keyHashLength size

variable {tx : Tx} {i : Nat}

/-- The final signature byte selects the legacy hash type. The entire
signature determines which script code goes into that hash. -/
theorem keyHashSignature_code {pub : List UInt8} {method : UInt8} (size : hash.length = 20)
    (last : sig.getLast? = some method) :
    keyHashSignature tx i hash sig pub = Ecdsa.verifyEncoded false pub sig.dropLast
      (Sighash.legacy (keyHashCode hash sig) tx i method.toUInt32).bytes := by
  simp only [keyHashSignature, last, findAndDelete_keyHashCode size]

/-- For two nonempty unlocking pushes, the selected input's verdict
uses the signature's actual last byte and the exact legacy script code. -/
theorem scriptCheck_keyHashCode {coins : List Coin} {input : TxIn} {coin : Coin}
    {signature key : Token} (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    ∃ method : UInt8, signature.data.getLast? = some method ∧
      scriptCheck .none coins i tx = (decide (Hash160.hash160 key.data = hash) &&
        Ecdsa.verifyEncoded false key.data signature.data.dropLast
          (Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).bytes) := by
  have pos := (unlock.bounds signature (by simp)).1
  have last : signature.data.length - 1 < signature.data.length := by omega
  have byte : signature.data.getLast? = some signature.data[signature.data.length - 1] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem last]
  exact ⟨_, byte, by rw [scriptCheck_keyHash ordered selected spent unlock locking size,
    keyHashSignature_code size byte]⟩

end BtcLean.Impl.ISA.Spend
