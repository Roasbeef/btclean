import BtcLean.Impl.ISA.Spend.SplitBoundary
import BtcLean.Impl.ISA.Spend.KeyHash
import BtcLean.Impl.ISA.Spend.KeyShape
import BtcLean.Impl.ISA.Spend.TxLimits

/-!
  # Common x86-64 and RV64 legacy hash-call examples

  The selected input is last in a three-input transaction with one
  output. Its coin value exceeds 32 bits. The signatures exercise
  the one-byte path and the longest Script item on a bulk copy.
  The keys satisfy the tag and size tests. These examples require
  neither valid curve points nor successful signatures.

  Checked claims:
  * A singleton 0x83 signature selects missing-output SINGLE.
  * A full 520-byte signature ending in 0x81 selects the ordinary path.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

-- The largest test item has 520 bytes plus the two push headers and key.
set_option maxRecDepth 32768

/-- The same input, spent output and two unlocking pushes checked on both targets. -/
structure Fixture where
  /-- The transaction has three inputs and one output. -/
  tx : Tx
  /-- The selected input is the third one. -/
  input : TxIn
  /-- The supplied spent output has a P2PKH script. -/
  coin : Coin
  /-- The first push includes the final hash-type byte. -/
  signature : Script.Token
  /-- The second push has a recognized public key tag and length. -/
  key : Script.Token
  /-- The script commits to this HASH160 value. -/
  hash : List UInt8
  /-- The transaction fits in the two caller arenas. -/
  limits : TxLimits tx.body
  /-- The input belongs to this transaction at index two. -/
  selected : tx.body.inputs.val[2]? = some input
  /-- The actual script parses into exactly the two pushes. -/
  seq : PushSequence input.scriptSig.code.val [signature, key]
  /-- The locking script has the stated commitment. -/
  pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash
  /-- The commitment has 20 bytes. -/
  size : hash.length = 20
  /-- The key bytes hash to the original commitment. -/
  same : Hash160.hash160 key.data = hash
  /-- The key passes the checker's initial tag and size tests. -/
  good : HasKeyShape key.data

private def fixture (bytes : List UInt8) (signature key : Script.Token)
    (small : bytes.length ≤ 10000) (seq : PushSequence bytes [signature, key])
    (good : HasKeyShape key.data) : Fixture :=
  let hash := Hash160.hash160 key.data
  let pk := Script.payToPubKeyHashScript hash
  let coin : Coin := ⟨⟨0x123456789abcd, ⟨⟨pk,
    by rw [keyHashLength (Hash160.hash160_length key.data)]; decide⟩⟩⟩, ⟨1, false⟩⟩
  ⟨SplitBoundary.tx bytes small, SplitBoundary.input bytes small, coin, signature, key, hash,
    ⟨by change 3 ≤ 2 ^ 15; decide, by change 1 ≤ 2 ^ 17; decide, by
      change 1 + (1 + (bytes.length + 0)) ≤ 2 ^ 20
      omega, by change 1 ≤ 2 ^ 20; decide⟩,
    rfl, seq, rfl, Hash160.hash160_length _, rfl, good⟩

private def compressed : List UInt8 := 2 :: List.replicate 32 90

/-- A single hash-type byte precedes a 33-byte key. -/
def singleton : Fixture :=
  fixture (1 :: 0x83 :: 33 :: compressed) ⟨1, [0x83]⟩ ⟨33, compressed⟩ (by decide)
    (.cons (rest := 33 :: compressed) (by decide +kernel) (by decide) (by decide)
      (.cons (rest := []) (by decide +kernel) (by decide) (by decide) .nil)) (by rfl)

private def expanded : List UInt8 := 4 :: List.replicate 64 85

private def largest : List UInt8 := List.replicate 519 165 ++ [0x81]

/-- A full PUSHDATA2 element ending in 0x81 precedes a 65-byte key. -/
def bulk : Fixture :=
  fixture (77 :: 8 :: 2 :: (largest ++ 65 :: expanded)) ⟨77, largest⟩ ⟨65, expanded⟩ (by decide)
    (.cons (rest := 65 :: expanded) (by decide +kernel) (by decide) (by decide)
      (.cons (rest := []) (by decide +kernel) (by decide) (by decide) .nil)) (by rfl)

/-- The selected singleton has no output at index two. Its full last
byte selects SINGLE, leaving an empty signature after shortening. -/
theorem singleton_fields :
    singleton.signature.data = [0x83] ∧ singleton.key.data.length = 33 ∧
    singleton.coin.output.value = 0x123456789abcd ∧
    Script.Sighash.isSingle 0x83 ∧ singleton.tx.body.outputs.val.length ≤ 2 := by
  decide

/-- The bulk example has 520 signature bytes and the full 65-byte key.
Its last byte selects an ordinary preimage despite the absent output. -/
theorem bulk_fields :
    bulk.signature.data.length = 520 ∧ bulk.signature.data.getLast? = some 0x81 ∧
    bulk.key.data.length = 65 ∧ bulk.coin.output.value = 0x123456789abcd ∧
    ¬Script.Sighash.isSingle 0x81 := by
  decide

end BtcLean.Impl.ISA.Spend.LegacyHashExample
