import BtcLean.Impl.ISA.Core.LegacyEncoded
import BtcLean.Impl.ISA.Core.LegacyImage
import BtcLean.Impl.ISA.Core.StackItems

/-!
  # Functional P2PKH signing inputs at the Core checker

  The lower stack item supplies the signature and its final hash-type
  byte. The next item supplies the public key. The script object must
  already contain the exact result of signature deletion. The theorem
  compares a pure calculation on memory with the independent Script
  rule. It leaves the linked calls and returns open.

  Checked claims:
  * Reading each vector yields exactly the represented operand.
  * Both P2PKH script-code forms give the independent legacy digest.
  * For matching hashes, the two original pushes and a preserved
    checker give the selected verdict with flags clear.
-/

namespace BtcLean.Impl.ISA.Core.Legacy.Readback

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open BtcLean.Script BtcLean.Secp256k1
open Spend (keyHashCode PushSequence)

/-- Read a byte vector using its start and end pointers. -/
def item (m : Memory) (vec : Word) : List UInt8 :=
  let start := readLE m vec 8
  ShaReply.argument m start (readLE m (vec + 8) 8 - start)

/-- Compute the expected legacy signature check from a represented
checker, processed script object and two stack vectors. -/
def checkSignature (m : Memory) (p obj array : Word) : Bool :=
  let sig := item m array
  match sig.getLast? with
  | none => false
  | some method =>
    Ecdsa.verifyEncoded false (item m (array + 24)) sig.dropLast
      (signingHash (signingBytes m p obj method.toUInt32)).bytes

variable {m : Memory} {p obj ptr stop amount array signPtr keyPtr : Word}
  {tx : Tx} {i : Nat} {hash sig : List UInt8}

/-- Every bounded represented operand can be read from its own header. -/
theorem readItem {vec buf limit : Word} {bytes : List UInt8}
    (view : Output.Holds m vec buf limit bytes) (bound : bytes.length < 2 ^ 64) :
    item m vec = bytes := by
  simp only [item, view.1.1, view.1.2.1, BitVec.add_comm buf, BitVec.add_sub_cancel]
  exact ShaReply.reads rfl bound view.2

/-- The complete or shortened P2PKH script object gives the same
digest as the independent legacy rule for every hash type. -/
theorem keyHashDigest (args : CheckerFields m p transaction i amount)
    (view : BodyAt m tx.body) (limits : Spend.TxLimits tx.body)
    (valid : i < tx.body.inputs.val.length) (size : hash.length = 20)
    (storage : Storage m obj ptr (keyHashCode hash sig).length)
    (data : ScriptRange m ptr stop (keyHashCode hash sig)) (method : UInt32) :
    signingHash (signingBytes m p obj method) =
      Sighash.legacy (keyHashCode hash sig) tx i method :=
  hash_eq (code := Spend.LegacyInputs.keyHashScript hash sig size) args view limits valid
    storage data (Spend.LegacyInputs.keyHash_encoded size) method

/-- At a selected matching P2PKH spend with clear flags the expected
signature check on the represented memory equals the input verdict. -/
theorem agrees_of_weight {b : Block} {coins : List Coin} {input : TxIn} {coin : Coin}
    {signature key : Token} (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (keep : Tokenizer.Keeps region (image tx.body i coin) m)
    (stack : StackItems.Contents m array [(signPtr, signature.data), (keyPtr, key.data)])
    (storage : Storage m obj ptr (keyHashCode hash signature.data).length)
    (data : ScriptRange m ptr stop (keyHashCode hash signature.data)) :
    checkSignature m checker obj array = scriptCheck .none coins i tx := by
  have limits := Spend.TxLimits.of_weight weight member
  obtain ⟨args, view⟩ := fields limits selected keep
  have valid : i < tx.body.inputs.val.length := (List.getElem?_eq_some_iff.mp selected).choose
  obtain ⟨method, last, check⟩ :=
    Spend.scriptCheck_keyHashCode ordered selected spent unlock locking size
  have sigBound := (unlock.bounds signature (by simp)).2
  have keyBound := (unlock.bounds key (by simp)).2
  have digest := keyHashDigest args view limits valid size storage data method.toUInt32
  simp only [check, same, decide_true, Bool.true_and, checkSignature,
    readItem stack.head (by omega), readItem stack.tail.head (by omega), last, digest]

end BtcLean.Impl.ISA.Core.Legacy.Readback
