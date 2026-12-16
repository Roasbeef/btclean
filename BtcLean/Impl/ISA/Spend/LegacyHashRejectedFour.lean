import BtcLean.Impl.ISA.Spend.KeyHashSingleRejections
import BtcLean.Impl.ISA.X86.VerifyUnlockDisposeExample

/-!
  # Two P2PKH parser failures at all four public returns

  The third input signs with SINGLE and ANYONECANPAY but the
  transaction has just one output. In each example exactly one of
  the two independent parsers succeeds.

  Checked claims:
  * The generator key and an empty DER body give four rejections.
  * A parseable signature with the failed compressed key gives four rejections.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 KeyHashFixture
open X86.Verify.SequencePool.KeyHash.LegacyExample (failedKey)
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

private def sample (f : Fixture) : BtcLean.Block :=
  ⟨⟨1, 0, 0, 0, 0, 0⟩, ⟨[f.tx], by change 1 < 2 ^ 64; decide⟩⟩

/-- The third input fails the independent check. Every admitted
execution rejects and the four public results can be read back. -/
def RejectedFour (encode : Point → Vector UInt8 64) (f : Fixture) : Prop :=
  Script.scriptCheck .none (List.replicate 3 f.coin) 2 f.tx = false ∧
    SingleRejections encode f.tx 2 f.input f.coin f.hash f.signature f.key 0x83 false ∧
    SingleRejectReadbacks encode f.tx 2 f.input f.coin f.hash f.signature f.key 0x83

private theorem four (encode : Point → Vector UInt8 64) (f : Fixture)
    (weight : (sample f).WeightWithinLimit) (length : f.tx.body.inputs.val.length = 3)
    (last : f.signature.data.getLast? = some 0x83) (missing : f.tx.body.outputs.val.length ≤ 2)
    (failed : keyParses f.key.data = false ∨ f.signature.data.dropLast = []) :
    RejectedFour encode f := by
  obtain ⟨verdict, runs⟩ := reject_single_four_of_weight (coins := List.replicate 3 f.coin)
    encode weight (.head _) length.symm f.selected rfl f.seq f.pk f.size f.same f.good last
    (by decide) missing failed
  rw [verdict] at runs
  exact ⟨verdict, runs, runs.witness f.good⟩

/-- With only the hash method in the first push the generator key
parses but the signature body is empty. All four binaries reject. -/
theorem parsedSingleton_rejects_four (encode : Point → Vector UInt8 64) :
    keyParses parsedSingleton.key.data = true ∧
    parsedSingleton.signature.data.dropLast = [] ∧ RejectedFour encode parsedSingleton :=
  ⟨parsedSingleton_key.2, rfl,
    four encode parsedSingleton (by decide +kernel) rfl rfl (by decide)
      (.inr rfl)⟩

/-- The other input has an in-range DER pair and a matching compressed
key that fails SEC1 parsing. All four binaries reject. -/
theorem failedKey_rejects_four (encode : Point → Vector UInt8 64) :
    keyParses failedKey.key.data = false ∧
    signatureParses failedKey.signature.data.dropLast = true ∧ RejectedFour encode failedKey := by
  have failed : keyParses failedKey.key.data = false := by decide +kernel
  exact ⟨failed, by decide +kernel,
    four encode failedKey (by decide +kernel) rfl (by decide +kernel)
      (by decide) (.inl failed)⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
