import BtcLean.Impl.ISA.X86.VerifyUnlockDisposeWitness
import BtcLean.Impl.ISA.X86.VerifyUnlockParserExample
import BtcLean.Impl.ISA.Spend.LegacyHashParsedKey

/-!
  # Two public rejections of the third P2PKH input

  The generator forces the verifier through its empty DER path.
  A second fixture uses a nonempty parseable DER pair and the
  original malformed compressed key, forcing the SEC1 failure.
  The sample block supplies the transaction weight bound only.

  Checked claims:
  * The public return after a successful key parse rejects the
    singleton through the empty signature check.
  * The public return for a nonempty signature rejects a key
    that fails SEC1 despite its recognized tag and length.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.LegacyExample

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Secp256k1 (Point)
open Spend.LegacyHashExample (Fixture singleton parsedSingleton parsedSingleton_key)
open private fixture from BtcLean.Impl.ISA.Spend.LegacyHashExample

set_option maxRecDepth 65536

private def pair : List UInt8 := BtcLean.Secp256k1.Der.encode 1 1 ++ [0x83]

/-- A parseable signature prefix uses the original malformed key. -/
def failedKey : Fixture :=
  fixture (9 :: (pair ++ 33 :: singleton.key.data)) ⟨9, pair⟩ singleton.key (by decide +kernel)
    (.cons (rest := 33 :: singleton.key.data) (by decide +kernel) (by decide) (by decide +kernel)
      (.cons (rest := []) (by decide +kernel) (by decide +kernel) (by decide) .nil))
    singleton.good

private def sample (f : Fixture) : BtcLean.Block :=
  ⟨⟨1, 0, 0, 0, 0, 0⟩, ⟨[f.tx], by change 1 < 2 ^ 64; decide⟩⟩

/-- The fixture's third input reaches the checked public return
with a false Boolean, error 2 and a matching Script rejection. -/
def Rejected (encode : Point → Vector UInt8 64) (f : Fixture) : Prop :=
  ∃ out, SingleRejection encode f.tx 2 f.coin f.hash f.signature.data f.key.data 0x83 out ∧
    out.pc = 0x5000 ∧ out.regs 0 = 0 ∧ (readLE out.mem (registers 9) 4).truncate 32 = 2 ∧
    Script.scriptCheck .none (List.replicate 3 f.coin) 2 f.tx = false

private theorem reject (encode : Point → Vector UInt8 64) (f : Fixture)
    (weight : (sample f).WeightWithinLimit) (length : f.tx.body.inputs.val.length = 3)
    (last : f.signature.data.getLast? = some 0x83) (missing : f.tx.body.outputs.val.length ≤ 2)
    (failed : Spend.keyParses f.key.data = false ∨ f.signature.data.dropLast = []) :
    Rejected encode f :=
  existsSingleRejection_of_weight (coins := List.replicate 3 f.coin) encode weight (.head _)
    length.symm f.selected (by rfl) f.seq f.pk f.size f.same f.good last (by decide) missing failed

/-- The generator passes SEC1 and the empty signature still causes
the checked public return with error 2. -/
theorem parsed_rejects (encode : Point → Vector UInt8 64) :
    Spend.keyParses parsedSingleton.key.data = true ∧
    parsedSingleton.signature.data.dropLast = [] ∧ Rejected encode parsedSingleton :=
  ⟨parsedSingleton_key.2, rfl,
    reject encode parsedSingleton (by decide +kernel) rfl rfl (by decide) (.inr rfl)⟩

/-- A nonempty parseable DER pair paired with the failed compressed
key reaches the checked public return with the same error. -/
theorem failed_rejects (encode : Point → Vector UInt8 64) :
    Spend.keyParses failedKey.key.data = false ∧
    Spend.signatureParses failedKey.signature.data.dropLast = true ∧
    failedKey.signature.data.dropLast.length = 8 ∧ Rejected encode failedKey :=
  ⟨singleton_key, by decide +kernel, by decide +kernel,
    reject encode failedKey (by decide +kernel) rfl (by decide +kernel)
      (by decide) (.inl singleton_key)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.LegacyExample
