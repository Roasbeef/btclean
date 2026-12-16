import BtcLean.Script.SigOps.Templates
import BtcLean.Impl.ISA.Spend.LegacyHashPresent

/-!
  # A common P2PKH input for ordinary signing modes

  The first two inputs, four output amounts and selected key stay
  fixed. Only the first push of the selected unlocking script
  changes with the signature and its method byte.

  Checked claims:
  * The same third input and committed script determine each preimage.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script

set_option maxRecDepth 65536


open private fixture from BtcLean.Impl.ISA.Spend.LegacyHashExample
open private generatorKey from BtcLean.Impl.ISA.Spend.LegacyHashParsedKey

/-- The signing message uses all four original outputs before
applying the selected legacy method at input two. -/
def modeMessage (method : UInt8) : List UInt8 :=
  Sighash.legacyPreimage (payToPubKeyHashScript signedAll.hash) present.body 2 method.toUInt32

/-- The public test key and nonce are both one. The first scalar
is the generator's x coordinate. -/
def modeFirst : Nat :=
  0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798

/-- A direct push carries the strict encoding and the chosen
method byte. The second push carries the uncompressed generator. -/
def modeSource (method : UInt8) (second : Nat) (bound : second < groupOrder) : Fixture :=
  let body := Der.encode modeFirst second ++ [method]
  have len : body.length < 76 := by
    have size := Der.length_le_of_isStrict
      (Der.isStrict_encode (by decide : modeFirst < groupOrder) bound)
    simp only [body, List.length_append, List.length_singleton]
    omega
  fixture (UInt8.ofNat body.length :: (body ++ 65 :: generatorKey))
    ⟨UInt8.ofNat body.length, body⟩ ⟨65, generatorKey⟩
    (by rw [List.length_cons, List.length_append]
        have : (65 :: generatorKey).length = 66 := by decide +kernel
        omega)
    (.cons (Token.read_pushEncoding len _)
      (by change 0 < body.length; simp [body]) (by change body.length ≤ 520; omega)
      (.cons (rest := []) (by decide +kernel) (by decide +kernel) (by decide) .nil))
    (keyShape_of_parse (parseSec1_serializeUncompressed Point.generator_onCurve))

/-- The four-output transaction keeps the unlocking input at index two. -/
def modeTx (f : Fixture) : Tx :=
  .legacy { f.tx.body with outputs := present.body.outputs } (by
    intro empty
    have bad := f.selected
    rw [empty] at bad
    contradiction)

/-- The selected input is preserved when we replace the output vector. -/
theorem modeTx_selected (f : Fixture) : (modeTx f).body.inputs.val[2]? = some f.input :=
  f.selected

/-- For every method byte and second scalar the ordered inputs
and outputs give the same signing preimage as the original template. -/
theorem modeSource_preimage (method : UInt8) (second : Nat) (bound : second < groupOrder) :
    let f := modeSource method second bound
    Sighash.legacyPreimage (payToPubKeyHashScript f.hash) (modeTx f).body 2 method.toUInt32 =
      modeMessage method := by
  rfl

end BtcLean.Impl.ISA.Spend.LegacyHashExample
