import BtcLean.Impl.ISA.Core.LegacyLocal

/-!
  # Core's local operands after a legacy digest return

  A machine proof must supply the returned digest bytes and both
  local operands from the same memory. The functional verification
  test then uses that digest directly. Executing the linked ECDSA
  verifier and returning the resulting verdict remain separate.

  Checked claims:
  * Reading the local key, shortened signature and actual returned
    digest gives the selected clear-flags P2PKH Script verdict.
-/

namespace BtcLean.Impl.ISA.Core.Legacy.Readback

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1

/-- The expected ECDSA test on two local operands and a returned digest. -/
def resultTest (m : Memory) (pub vec digest : Word) : Bool :=
  Ecdsa.verifyEncoded false (localKey m pub) (item m vec) (ShaReply.argument m digest 32)

variable {m : Memory} {pub vec digest buf limit : Word}
  {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {coins : List Coin}
  {hash : List UInt8} {signature key : Script.Token} {method : UInt8}

/-- For a matching two-push P2PKH input, checking the local copies
against the returned legacy digest gives the original Script verdict
with flags clear. -/
theorem resultTest_eq (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some method)
    (bytes : ∀ j, ∀ hj : j < key.data.length, m (pub + word j) = key.data[j].toBitVec)
    (shorter : Output.Holds m vec buf limit signature.data.dropLast)
    (result : ShaReply.argument m digest 32 =
      (Script.Sighash.legacy (Spend.keyHashCode hash signature.data) tx i method.toUInt32).bytes) :
    resultTest m pub vec digest = Script.scriptCheck .none coins i tx := by
  obtain ⟨actual, endByte, check⟩ :=
    Spend.scriptCheck_keyHashCode ordered selected spent seq pk size
  have eq := Option.some.inj (endByte.symm.trans last)
  subst actual
  have bound := (seq.bounds signature (by simp)).2
  have fit : signature.data.dropLast.length < 2 ^ 64 := by rw [List.length_dropLast]; omega
  simp only [resultTest, readLocalKey shape bytes, readItem shorter fit, result, check, same,
    decide_true, Bool.true_and]

end BtcLean.Impl.ISA.Core.Legacy.Readback
