import BtcLean.Impl.ISA.Spend.KeyHashPairAgreement
import BtcLean.Impl.ISA.Spend.LegacyHashInvalidPair

/-!
  # Two P2PKH spends with opposite verdicts at all four returns

  Both spends use the generator key, the same key hash and the same
  missing-output SINGLE digest. Each signature parses into two
  full-width fields. Only the first passes the signature check.

  Checked claims:
  * Each of the four public calls returns for both spends.
  * The return values agree with the independent Script verdict.
  * A concrete faithful representation exhibits both outcomes.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script KeyHashFixture Core.SecpParse
open private sampleBlock from BtcLean.Impl.ISA.Spend.LegacyHashParsedSignature

set_option maxRecDepth 65536

variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}

/-- The independent verdict agrees with all four public return paths
and their reached registers on the third input of this fixture. -/
def PairFour (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (f : Fixture) (coins : List Coin) (ok : Bool) : Prop :=
  scriptCheck .none coins 2 f.tx = ok ∧
  ∃ left right, Pair32 f.signature.data.dropLast left right ∧
    SinglePairRuns encode sig f.tx 2 f.input f.coin f.hash f.signature f.key 0x83 left right ok ∧
    SinglePairReadbacks encode sig f.tx 2 f.input f.coin f.hash f.signature f.key 0x83 left right ok

/-- All four public paths accept the signed input for every faithful
representation of the parsed objects. -/
theorem signedSingle_agree_four (rep : Faithful encode sig) :
    PairFour encode sig signedSingle signedCoins true := by
  obtain ⟨⟨key, _⟩, last, single, missing⟩ := signedSingle_fields
  obtain ⟨l, r, pair, first, second, lo, hi⟩ := signedSingle_fields32
  have weight : sampleBlock.WeightWithinLimit := by decide +kernel
  have member : signedSingle.tx ∈ sampleBlock.txs.val := .head _
  have spent : signedCoins[2]? = some signedSingle.coin := rfl
  have run := agree_single_pair_four_of_weight rep weight member rfl signedSingle.selected spent
    signedSingle.seq signedSingle.pk signedSingle.size signedSingle.same key last single missing
    pair first second lo hi
  rw [signedSingle_accepts] at run
  exact ⟨signedSingle_accepts, l, r, pair, run⟩

/-- All four public paths reject the parsed but invalid signature
for every faithful representation of the parsed objects. -/
theorem invalidSingle_agree_four (rep : Faithful encode sig) :
    PairFour encode sig invalidSingle invalidCoins false := by
  obtain ⟨block, weight, member⟩ := invalidSingle_member
  obtain ⟨⟨key, _⟩, last, single, missing, _, _⟩ := invalidSingle_fields
  obtain ⟨l, r, pair, first, second, lo, hi⟩ := invalidSingle_fields32
  have spent : invalidCoins[2]? = some invalidSingle.coin := rfl
  have run := agree_single_pair_four_of_weight rep weight member rfl invalidSingle.selected spent
    invalidSingle.seq invalidSingle.pk invalidSingle.size invalidSingle.same key last single missing
    pair first second lo hi
  rw [invalidSingle_rejects] at run
  exact ⟨invalidSingle_rejects, l, r, pair, run⟩

/-- The same commitment and the same concrete encoding of parsed
objects witness both acceptance and rejection across all four binaries. -/
theorem parsedPair_examples :
    signedSingle.hash = invalidSingle.hash ∧
    PairFour pointBytes pairBytes signedSingle signedCoins true ∧
    PairFour pointBytes pairBytes invalidSingle invalidCoins false :=
  ⟨invalidSingle_fields.2.2.2.2.2.symm, signedSingle_agree_four faithful_example,
    invalidSingle_agree_four faithful_example⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
