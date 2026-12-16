import BtcLean.Impl.ISA.Spend.KeyHashAllPairAgreement
import BtcLean.Impl.ISA.Spend.LegacyHashAllVerdict

/-!
  # Two SIGHASH_ALL outcomes at all four public returns

  The two signatures differ in one byte. Both parse and both use
  the same 172-byte transaction preimage. The independent checker
  decides which one passes.

  Checked claims:
  * The same faithful object representation admits both public outcomes.
  * All four linked returns agree with the independent checker in each case.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script KeyHashFixture Core.SecpParse

variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

/-- All four targets return the independent verdict on the third
input of this fixture with the indicated parsed signature fields. -/
def AllFour (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (f : Fixture) (ok : Bool) : Prop :=
  scriptCheck .none allCoins 2 f.tx = ok ∧
    ∃ left right, Pair32 f.signature.data.dropLast left right ∧
      AllPairRuns encode sig f.tx 2 f.input f.coin f.hash f.signature f.key left right ok ∧
      AllPairReadbacks encode sig f.tx 2 f.input f.coin f.hash f.signature f.key left right ok

/-- Every fixture in the ordinary parsed family reaches all four public
returns with its independently computed result. -/
theorem AllFields.four {f : Fixture} {ok : Bool} (fields : AllFields f)
    (rep : Faithful encode sig) (expected : scriptCheck .none allCoins 2 f.tx = ok) :
    AllFour encode sig f ok := by
  obtain ⟨⟨_, weight, member⟩, ordered, spent, good, _, _, last,
    ⟨a, b, pair, first, second, lo, hi⟩, _⟩ := fields
  have path := agree_all_pair_four_of_weight rep weight member ordered f.selected spent f.seq
    f.pk f.size f.same good last pair first second lo hi
  rw [expected] at path
  exact ⟨expected, a, b, pair, path⟩

/-- With one concrete faithful representation, all four binaries
accept the signed input and reject the changed signature for the
same coin and the same full-length signing message. -/
theorem parsedAll_examples :
    signedAll.coin = invalidAll.coin ∧ signedAll.signature.data ≠ invalidAll.signature.data ∧
    Sighash.legacyPreimage (payToPubKeyHashScript signedAll.hash) signedAll.tx.body 2 1 =
      allPreimage ∧
    Sighash.legacyPreimage (payToPubKeyHashScript invalidAll.hash) invalidAll.tx.body 2 1 =
      allPreimage ∧ allPreimage.length = 172 ∧
    AllFour pointBytes pairBytes signedAll true ∧
    AllFour pointBytes pairBytes invalidAll false :=
  ⟨all_preimages.2.2.1, all_preimages.2.1, rfl, all_preimages.1, all_preimages.2.2.2,
    signedAll_fields.four faithful_example signedAll_accepts,
    invalidAll_fields.four faithful_example invalidAll_rejects⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
