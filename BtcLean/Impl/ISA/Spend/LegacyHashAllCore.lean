import BtcLean.Impl.ISA.Spend.KeyHashAllCoreAgreement
import BtcLean.Impl.ISA.Spend.LegacyHashAllVerdict

/-!
  # Opposite results for the same 172-byte signing message

  A one-byte change keeps both signatures inside the same parser
  domain. The two public checks use the same crypto representation
  and spend the same coin. The signed input passes and the changed
  input reaches the ordinary false return.

  Checked claims:
  * The signed and changed signatures have opposite results on both targets.
  * One concrete faithful representation witnesses both outcomes.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script KeyHashFixture Core.SecpParse

variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

/-- Both Core targets return the independent verdict on the third
input of this fixture with the indicated parsed signature fields. -/
def AllCore (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (f : Fixture) (ok : Bool) : Prop :=
  scriptCheck .none allCoins 2 f.tx = ok ∧
    ∃ left right, Pair32 f.signature.data.dropLast left right ∧
      CoreAllRuns encode sig f.tx 2 f.input f.coin f.hash f.signature f.key left right ok ∧
      CoreAllReadbacks encode sig f.tx 2 f.input f.coin f.hash f.signature f.key left right ok

/-- Every fixture in the ordinary parsed family reaches both public
returns with its independently computed result. -/
theorem AllFields.core {f : Fixture} {ok : Bool} (fields : AllFields f)
    (rep : Faithful encode sig) (expected : scriptCheck .none allCoins 2 f.tx = ok) :
    AllCore encode sig f ok := by
  obtain ⟨⟨_, weight, member⟩, ordered, spent, good, _, _, last,
    ⟨a, b, pair, first, second, lo, hi⟩, _⟩ := fields
  have path := agree_all_pair_core_of_weight rep weight member ordered f.selected spent f.seq
    f.pk f.size f.same good last pair first second lo hi
  rw [expected] at path
  exact ⟨expected, a, b, pair, path⟩

/-- With one concrete faithful representation, both Core binaries
accept the signed input and reject the changed signature for the
same coin and the same full-length signing message. -/
theorem coreAll_examples :
    signedAll.coin = invalidAll.coin ∧ signedAll.signature.data ≠ invalidAll.signature.data ∧
    Sighash.legacyPreimage (payToPubKeyHashScript signedAll.hash) signedAll.tx.body 2 1 =
      allPreimage ∧
    Sighash.legacyPreimage (payToPubKeyHashScript invalidAll.hash) invalidAll.tx.body 2 1 =
      allPreimage ∧ allPreimage.length = 172 ∧
    AllCore pointBytes pairBytes signedAll true ∧ AllCore pointBytes pairBytes invalidAll false :=
  ⟨all_preimages.2.2.1, all_preimages.2.1, rfl, all_preimages.1, all_preimages.2.2.2,
    signedAll_fields.core faithful_example signedAll_accepts,
    invalidAll_fields.core faithful_example invalidAll_rejects⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
