import BtcLean.Impl.ISA.Spend.LegacyHashExample
import BtcLean.Impl.ISA.Spend.KeyHashParses

/-!
  # A missing-output SINGLE with a parsed public key

  The previous singleton has a recognized key shape but fails SEC1.
  This one uses the uncompressed encoding of the generator so that
  the linked verifier must continue to the empty DER input.

  Checked claims:
  * The selected third input has no corresponding output and the
    singleton 0x83 signature still shortens to the empty vector.
  * The copied 65-byte key parses to the generator itself.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1
open private fixture from BtcLean.Impl.ISA.Spend.LegacyHashExample

set_option maxRecDepth 32768

private def generatorKey : List UInt8 := serializeUncompressed Point.generator

/-- The third input pushes only a method byte and the 65-byte generator key. -/
def parsedSingleton : Fixture :=
  fixture (1 :: 0x83 :: 65 :: generatorKey) ⟨1, [0x83]⟩ ⟨65, generatorKey⟩ (by decide +kernel)
    (.cons (rest := 65 :: generatorKey) (by decide +kernel) (by decide) (by decide)
      (.cons (rest := []) (by decide +kernel) (by decide +kernel) (by decide) .nil))
    (keyShape_of_parse (parseSec1_serializeUncompressed Point.generator_onCurve))

/-- The new singleton has the same missing-output SINGLE and empty
signature prefix as the original, but with a full-length key. -/
theorem parsedSingleton_fields :
    parsedSingleton.signature.data = [0x83] ∧ parsedSingleton.key.data.length = 65 ∧
    Script.Sighash.isSingle 0x83 ∧ parsedSingleton.tx.body.outputs.val.length ≤ 2 := by
  decide +kernel

/-- The independent SEC1 parser reconstructs the actual generator. -/
theorem parsedSingleton_key :
    parseSec1 parsedSingleton.key.data = some Point.generator ∧
    keyParses parsedSingleton.key.data = true := by
  have ok : parseSec1 parsedSingleton.key.data = some Point.generator :=
    parseSec1_serializeUncompressed Point.generator_onCurve
  exact ⟨ok, by rw [keyParses, ok]; rfl⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
