import BtcLean.Impl.ISA.Spend.LegacyHashLaxVerdicts

/-!
  # A single empty witness item on the signed P2PKH input

  A witness with one empty item is nonempty. The same signed
  transaction body can therefore test the witness rule alone
  or together with DERSIG.

  Checked claims:
  * Changing only witnesses preserves the clear-flags decision.
  * One empty item triggers witness rejection on both signed ALL encodings.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script KeyHashFixture Core.SecpParse

variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

/-- Replacing only the transaction witnesses keeps the clear-flags
P2PKH decision. With flags active, the selected witness and strict
signature encoding give the two additional requirements. -/
theorem flags_of_same_body {tx altered : Tx} {coins : List Coin} {i : Nat}
    {input : TxIn} {coin : Coin} {signature key : Token} {hash : List UInt8}
    (flags : Flags) (eq : altered.body = tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    scriptCheck flags coins i altered =
      (scriptCheck .none coins i tx && (!flags.derSig || Der.isStrict signature.data.dropLast) &&
        (!flags.witness || (altered.inputWitness i).isEmpty)) := by
  have ordered' : coins.length = altered.body.inputs.val.length := by rw [eq, ordered]
  have selected' : altered.body.inputs.val[i]? = some input := by rw [eq, selected]
  rw [scriptCheck_keyHashFlags flags ordered' selected' spent seq pk size,
    scriptCheck_keyHash ordered selected spent seq pk size,
    scriptCheck_keyHash ordered' selected' spent seq pk size]
  simp only [keyHashSignature, Sighash.legacy, eq]

private def extraItem : WitnessStack := ⟨[⟨[], by decide⟩], by decide⟩

/-- The selected input carries a witness of one empty byte string.
The two other inputs carry empty stacks. -/
def unexpected (f : Fixture) : Tx :=
  let earlier := PositiveExample.tx.body.inputs.val.tail.map fun input =>
    SegwitInput.mk input ⟨[], by decide⟩
  let final := SegwitInput.mk f.input extraItem
  .segwit 1 ⟨earlier ++ [final], by change 3 < 2 ^ 64; decide⟩
    PositiveExample.tx.body.outputs 0
    ⟨final, List.mem_append_right _ (by simp), by intro empty; cases empty⟩

/-- With the original strict ALL signature, the extra witness is
the only remaining reason to reject this selected input. -/
theorem signedAll_unexpected (flags : Flags) :
    scriptCheck flags allCoins 2 (unexpected signedAll) = (!flags.witness) := by
  obtain ⟨_, ordered, spent, _, _, strict, _⟩ := signedAll_fields
  rw [flags_of_same_body flags (tx := signedAll.tx) (altered := unexpected signedAll) rfl
    ordered signedAll.selected spent
    signedAll.seq signedAll.pk signedAll.size, signedAll_accepts, strict]
  change (true && (!flags.derSig || true) && (!flags.witness || false)) = _
  simp

/-- With the long encoding, either witness enforcement or DERSIG
suffices to reject the otherwise valid ALL signature. -/
theorem laxAll_unexpected (flags : Flags) :
    scriptCheck flags allCoins 2 (unexpected laxAll) = (!flags.derSig && !flags.witness) := by
  obtain ⟨_, ordered, spent, _, _, _, strict, _, ok⟩ := lax_examples.1
  rw [flags_of_same_body flags (tx := laxAll.tx) (altered := unexpected laxAll) rfl
    ordered laxAll.selected spent
    laxAll.seq laxAll.pk laxAll.size, ok, strict]
  change (true && (!flags.derSig || false) && (!flags.witness || false)) = _
  simp

end BtcLean.Impl.ISA.Spend.LegacyHashExample
