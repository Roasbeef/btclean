import BtcLean.Impl.ISA.Spend.KeyHashBadScalar
import BtcLean.Impl.ISA.Spend.LegacyHashBadVerdict
import BtcLean.Impl.ISA.Spend.LegacyHashShortVerdict

/-!
  # Six strict signatures at the four public returns

  The scalar parser and the verification equation answer
  different questions. These examples keep their outcomes
  separate and use the same input and signing digest.

  Checked claims:
  * Both clients agree on the public outcome for every example.
  * The scalar parser succeeds for two inputs and fails for four.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script KeyHashFixture Core.SecpParse

variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

/-- The strict signature fixes two separate results, the btcd
parser test and the four public verdicts. Every fixture uses
the same digest and the same concrete representation of objects. -/
def EncodedFour (f : Fixture) (parses ok : Bool) : Prop :=
  Der.isStrict f.signature.data.dropLast = true ∧
    signatureParses f.signature.data.dropLast = parses ∧
    (Sighash.legacy (keyHashCode f.hash f.signature.data) f.tx 2 1).bytes = allDigest ∧
    scriptCheck .none allCoins 2 f.tx = ok ∧
    ∃ a b p q, StrictFields f.signature.data.dropLast a b p q ∧
      AllEncodedRuns pointBytes pairBytes f.tx 2 f.input f.coin f.hash
        f.signature f.key a b p q ok ∧
      AllEncodedReadbacks pointBytes pairBytes f.tx 2 f.input f.coin f.hash
        f.signature f.key a b p q ok

private theorem encoded {f : Fixture} {parses ok : Bool} {block : BtcLean.Block}
    (weight : block.WeightWithinLimit) (member : f.tx ∈ block.txs.val)
    (ordered : allCoins.length = f.tx.body.inputs.val.length) (spent : allCoins[2]? = some f.coin)
    (good : keyParses f.key.data = true) (strict : Der.isStrict f.signature.data.dropLast = true)
    (last : f.signature.data.getLast? = some 1)
    (parse : signatureParses f.signature.data.dropLast = parses)
    (digest : (Sighash.legacy (keyHashCode f.hash f.signature.data) f.tx 2 1).bytes = allDigest)
    (test : scriptCheck .none allCoins 2 f.tx = ok) : EncodedFour f parses ok := by
  have runs := agree_all_encoded_four_of_weight faithful_example weight member ordered f.selected
    spent f.seq f.pk f.size f.same good last strict
  dsimp only at runs
  rw [test] at runs
  exact ⟨strict, parse, digest, test, runs⟩

/-- A parsed signature reaches all four callers with its independent
verification outcome and a successful scalar parser test. -/
theorem ShortAllFields.encodedFour {f : Fixture} {ok : Bool} (fields : ShortAllFields f)
    (test : scriptCheck .none allCoins 2 f.tx = ok) : EncodedFour f true ok := by
  obtain ⟨⟨_, weight, member⟩, ordered, spent, good, passed, strict, last, _, digest⟩ := fields
  exact encoded weight member ordered spent good strict last passed digest test

/-- A zero or overflowing field fails scalar parsing in btcd. Both
Core verifiers reach the same negative public result through ECDSA. -/
theorem BadScalarFields.encodedFour {f : Fixture} (fields : BadScalarFields f)
    (test : scriptCheck .none allCoins 2 f.tx = false) : EncodedFour f false false := by
  obtain ⟨⟨_, weight, member⟩, ordered, spent, good, strict, last,
    ⟨a, b, p, q, pair, bad⟩, digest⟩ := fields
  exact encoded weight member ordered spent good strict last (badScalar_parse pair bad) digest test

/-- All four callers agree on one acceptance, one parsed rejection
and four scalar rejections. The latter cover zero, the group order
and a payload longer than 32 significant bytes on either side. -/
theorem encodedAll_examples :
    EncodedFour paddedAll true true ∧ EncodedFour tinyAll true false ∧
    EncodedFour zeroAll false false ∧ EncodedFour orderAll false false ∧
    EncodedFour wideFirstAll false false ∧ EncodedFour wideSecondAll false false :=
  ⟨paddedAll_fields.encodedFour paddedAll_accepts,
    tinyAll_fields.encodedFour tinyAll_rejects,
    zeroAll_fields.encodedFour zeroAll_rejects, orderAll_fields.encodedFour orderAll_rejects,
    wideFirstAll_fields.encodedFour wideFirstAll_rejects,
    wideSecondAll_fields.encodedFour wideSecondAll_rejects⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
