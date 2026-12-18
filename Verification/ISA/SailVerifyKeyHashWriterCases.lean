import SailVerifyKeyHashWriterPublicWitness
import BtcLean.Impl.ISA.Spend.LegacyHashAllVerdict

/-!
  # Paired SIGHASH_ALL public results

  Checked claims:
  * The signed and changed transactions yield opposite
    public results under all admitted representations,
    using the same signing message and digest.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

open VerifySplitFixture.KeyHash.LegacyWriter
open VerifySplitFixture.KeyHash.LegacyWriter.Modes
open Tokenizer (word)

set_option maxRecDepth 65536

open Spend.LegacyHashExample
open Core.SecpParse (Pair32 Faithful)

/-- A selected ALL fixture reaches the ordinary preimage and
digest under every faithful representation of crypto objects. -/
def AllCase (f : Fixture) (ok : Bool) : Prop :=
  Script.scriptCheck .none allCoins 2 f.tx = ok ∧
    Modes.message f.tx.body 2 f.hash f.signature.data 1 = allPreimage ∧
    (Script.Sighash.legacy (Spend.keyHashCode f.hash f.signature.data) f.tx 2 1).bytes =
      allDigest ∧
    ∃ left right, Pair32 f.signature.data.dropLast left right ∧
      ∀ encode sig, Faithful encode sig →
        Public encode sig f.tx 2 f.input f.coin f.hash f.signature f.key 1 left right ok

/-- The measured third input and shape supply the same caller
and ordinary signing mode throughout the paired verification. -/
theorem allCase {f : Fixture} {ok : Bool} (fields : AllFields f)
    (ne : f.signature.data ≠ f.hash)
    (message : Script.Sighash.legacyPreimage (Script.payToPubKeyHashScript f.hash)
      f.tx.body 2 1 = allPreimage)
    (expected : Script.scriptCheck .none allCoins 2 f.tx = ok) : AllCase f ok := by
  obtain ⟨⟨_, weight, member⟩, ordered, spent, good, _, _, last,
    ⟨left, right, pair, first, second, lo, hi⟩, digestAt⟩ := fields
  refine ⟨expected, ?_, digestAt, left, right, pair, ?_⟩
  · rw [Modes.message, Spend.keyHashCode, ite_eq_right ne]
    exact message
  intro encode sig rep
  rw [← expected]
  exact publicCall rep weight member ordered f.selected spent f.seq f.pk f.size f.same
    f.good good last (fun h => (by decide : ¬Script.Sighash.isSingle (1 : UInt8).toUInt32) h.1)
    pair first second lo hi

/-- Both signed and changed third inputs supply their measured
ALL caller and opposite independent verdicts. -/
theorem allCases : AllCase signedAll true ∧ AllCase invalidAll false :=
  ⟨allCase (f := signedAll) (ok := true) signedAll_fields
    (by intro h; have len : signedAll.signature.data.length = 71 := by decide +kernel
        rw [h, signedAll.size] at len; contradiction) rfl signedAll_accepts,
   allCase (f := invalidAll) (ok := false) invalidAll_fields
    (by intro h; have len : invalidAll.signature.data.length = 71 := by decide +kernel
        rw [h, invalidAll.size] at len; contradiction) all_preimages.1 invalidAll_rejects⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.allCase
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.allCases

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
