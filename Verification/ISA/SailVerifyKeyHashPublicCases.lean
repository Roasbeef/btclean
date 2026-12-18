import SailVerifyKeyHashWitness
import SailVerifyKeyHashSingleExample

/-!
  # The same paired client on two signatures

  Checked claims:
  * Each set of two actual scalars and the selected caller reaches
    its public verdict under every faithful object representation.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

set_option maxRecDepth 65536

open BtcLean.Secp256k1
open Core.SecpParse (Pair32 Faithful)
open Spend.LegacyHashExample

/-- The independent verdict and two concrete scalar fields
support paired verification for every faithful choice of objects. -/
def PublicCase (f : Fixture) (coins : List Coin) (ok : Bool) : Prop :=
  Script.scriptCheck .none coins 2 f.tx = ok ∧
    ∃ left right, Pair32 f.signature.data.dropLast left right ∧
      ∀ encode sig, Faithful encode sig →
        Public encode sig f.tx 2 f.input f.coin f.hash f.signature f.key 0x83 left right ok

/-- All admissible services return the selected verdict for
a matching 0x83 fixture with two unpadded in-range fields. -/
theorem publicCase (f : Fixture) {coins : List Coin} {ok : Bool}
    (member : ∃ b : BtcLean.Block, b.WeightWithinLimit ∧ f.tx ∈ b.txs.val)
    (ordered : coins.length = f.tx.body.inputs.val.length) (spent : coins[2]? = some f.coin)
    (parsed : Spend.keyParses f.key.data = true)
    (last : f.signature.data.getLast? = some 0x83) (missing : f.tx.body.outputs.val.length ≤ 2)
    (fields : ∃ a b, Pair32 f.signature.data.dropLast a b ∧ a.head? ≠ some 0 ∧
      b.head? ≠ some 0 ∧ natOfBytes a < groupOrder ∧ natOfBytes b < groupOrder)
    (expected : Script.scriptCheck .none coins 2 f.tx = ok) : PublicCase f coins ok := by
  obtain ⟨_, weight, mem⟩ := member
  obtain ⟨left, right, pair, first, second, lo, hi⟩ := fields
  refine ⟨expected, left, right, pair, ?_⟩
  intro encode sig rep
  rw [← expected]
  exact publicCall rep weight mem ordered f.selected spent f.seq f.pk f.size f.same f.good
    parsed last (by decide) missing pair first second lo hi

/-- Both signed fixtures reach their independent public outcomes
on the selected input for every admitted verification run. -/
theorem publicCases :
    PublicCase signedSingle signedCoins true ∧ PublicCase invalidSingle invalidCoins false := by
  have member : ∃ b : BtcLean.Block, b.WeightWithinLimit ∧ signedSingle.tx ∈ b.txs.val :=
    ⟨⟨⟨1, 0, 0, 0, 0, 0⟩, ⟨[signedSingle.tx], by decide⟩⟩, by decide +kernel, .head _⟩
  exact ⟨publicCase signedSingle member rfl rfl signedSingle_fields.1.1
    signedSingle_fields.2.1 signedSingle_fields.2.2.2 signedSingle_fields32 signedSingle_accepts,
    publicCase invalidSingle invalidSingle_member rfl rfl invalidSingle_fields.1.1
    invalidSingle_fields.2.1 invalidSingle_fields.2.2.2.1 invalidSingle_fields32
    invalidSingle_rejects⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.publicCase
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.publicCases

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
