import BtcLean.Impl.ISA.Spend.LegacyHashParsedKey

/-!
  # Two ordinary spends with different parser failures

  A commitment match precedes both parser failures. The first spend
  pushes the uncompressed generator after a single method byte. The
  second pushes an in-range DER pair and a recognized compressed key
  whose coordinates fail the key parser. Both use method one.

  Checked claims:
  * The empty DER case has a valid public key.
  * The failed key case has a parseable signature body.
  * Both transactions fit in a block and select the third input.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1

set_option maxRecDepth 65536

open private fixture from BtcLean.Impl.ISA.Spend.LegacyHashExample

/-- The recognized generator key follows a method byte with no DER body. -/
def emptyAll : Fixture :=
  fixture (1 :: 1 :: 65 :: parsedSingleton.key.data) ⟨1, [1]⟩ parsedSingleton.key
    (by decide +kernel)
    (.cons (rest := 65 :: parsedSingleton.key.data) (by decide +kernel) (by decide) (by decide)
      (.cons (rest := []) (by decide +kernel) (by decide +kernel) (by decide) .nil))
    parsedSingleton.good

private def shortPair : List UInt8 := Der.encode 1 1 ++ [1]

/-- The signature body encodes two ones and the key fails SEC1 parsing. -/
def failedKeyAll : Fixture :=
  fixture (9 :: (shortPair ++ 33 :: singleton.key.data)) ⟨9, shortPair⟩ singleton.key
    (by decide +kernel)
    (.cons (rest := 33 :: singleton.key.data) (by decide +kernel) (by decide) (by decide +kernel)
      (.cons (rest := []) (by decide +kernel) (by decide +kernel) (by decide) .nil))
    singleton.good

private def oneBlock (f : Fixture) : Block :=
  ⟨⟨1, 0, 0, 0, 0, 0⟩, ⟨[f.tx], by change 1 < 2 ^ 64; decide⟩⟩

/-- The ordinary input fits the transaction bounds and has a
specific parser failure after a method-one signature push. -/
def RejectFields (f : Fixture) : Prop :=
  (∃ b : Block, b.WeightWithinLimit ∧ f.tx ∈ b.txs.val) ∧
    f.tx.body.inputs.val.length = 3 ∧ f.signature.data.getLast? = some 1 ∧
    (keyParses f.key.data = false ∨ f.signature.data.dropLast = [])

/-- The key parses, but removing the method leaves no DER bytes. -/
theorem emptyAll_fields :
    keyParses emptyAll.key.data = true ∧ emptyAll.signature.data.dropLast = [] ∧
      RejectFields emptyAll :=
  ⟨parsedSingleton_key.2, rfl, ⟨oneBlock emptyAll, by decide +kernel, .head _⟩,
    rfl, rfl, .inr rfl⟩

/-- The in-range signature parses, but the matching key fails SEC1 parsing. -/
theorem failedKeyAll_fields :
    keyParses failedKeyAll.key.data = false ∧
      signatureParses failedKeyAll.signature.data.dropLast = true ∧
      RejectFields failedKeyAll := by
  have failed : keyParses failedKeyAll.key.data = false := by decide +kernel
  exact ⟨failed, by decide +kernel, ⟨oneBlock failedKeyAll, by decide +kernel, .head _⟩,
    rfl, by decide +kernel, .inl failed⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
