import BtcLean.Impl.ISA.Spend.KeyHashShortAllAgreement
import BtcLean.Impl.ISA.Spend.LegacyHashShortVerdict

/-!
  # The same two variable-width spends at all four returns

  Both transactions spend the same coin at input two. A sign byte
  extends the high-S signature. The other signature has two single
  bytes and reaches verification before it fails.

  Checked claims:
  * The two distinct signature lengths leave the 172-byte signing message unchanged.
  * All four public verdicts agree with Script on both examples.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script KeyHashFixture Core.SecpParse

variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

/-- Both client pairs return this verdict for the original unlocking
items. The measured signature is strict and parses before ECDSA. -/
def ShortFour (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (f : Fixture) (ok : Bool) : Prop :=
  scriptCheck .none allCoins 2 f.tx = ok ∧
    Der.isStrict f.signature.data.dropLast = true ∧
    signatureParses f.signature.data.dropLast = true ∧
    ∃ a b p q, ShortPair f.signature.data.dropLast a b p q ∧
      AllShortRuns encode sig f.tx 2 f.input f.coin f.hash f.signature f.key a b p q ok ∧
      AllShortReadbacks encode sig f.tx 2 f.input f.coin f.hash f.signature f.key a b p q ok

/-- The independent strict parser and Script result suffice to obtain
the matching public calls, status words and register values. -/
theorem ShortAllFields.four {f : Fixture} {ok : Bool} (fields : ShortAllFields f)
    (rep : Faithful encode sig) (test : scriptCheck .none allCoins 2 f.tx = ok) :
    ShortFour encode sig f ok := by
  obtain ⟨⟨_, weight, member⟩, ordered, spent, good, passed, strict, last, _, _⟩ := fields
  have path := agree_all_strict_four_of_weight rep weight member ordered f.selected spent f.seq
    f.pk f.size f.same good last strict passed
  dsimp only at path
  rw [test] at path
  exact ⟨test, strict, passed, path⟩

/-- All four machines accept the 72-byte sign-padded signature and
reject the nine-byte signature with two ones. Both use the same
spent coin, signing message and faithful crypto representation. -/
theorem shortAll_examples :
    paddedAll.coin = tinyAll.coin ∧
    paddedAll.signature.data.length = 72 ∧ tinyAll.signature.data.length = 9 ∧
    Sighash.legacyPreimage (payToPubKeyHashScript paddedAll.hash) paddedAll.tx.body 2 1 =
      allPreimage ∧
    Sighash.legacyPreimage (payToPubKeyHashScript tinyAll.hash) tinyAll.tx.body 2 1 =
      allPreimage ∧ allPreimage.length = 172 ∧
    ShortFour pointBytes pairBytes paddedAll true ∧
    ShortFour pointBytes pairBytes tinyAll false :=
  ⟨short_preimages.1, paddedAll_shape.1, tinyAll_shape.1, short_preimages.2.2.1,
    short_preimages.2.2.2.1, short_preimages.2.2.2.2,
    paddedAll_fields.four faithful_example paddedAll_accepts,
    tinyAll_fields.four faithful_example tinyAll_rejects⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
