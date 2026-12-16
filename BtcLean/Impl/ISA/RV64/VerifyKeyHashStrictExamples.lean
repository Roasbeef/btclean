import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictEncoded
import BtcLean.Impl.ISA.Spend.LegacyHashBadVerdict

/-!
  # Four strict scalar rejections at the public RV64 return

  The same input, coin and signing message are used in all four
  cases. Zero exercises a zero-count transfer on each side. The
  order and excessive widths use the two different reset paths.

  Checked claims:
  * All four bounded spends reach the original caller with x10 zero and status two.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}

open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)
open Core.SecpParse (ShortPair shortContent shortBody compactField shortByte)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {ptr address array : Word} {hash signature key : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c d e f g : State} {left right body : List UInt8}
  {pad skip : Nat}

open Core.SecpParse (StrictFields StrictPart keptDigits)
open Short (Args Moved EmptySlot Cursor site payload nonzeroHead)

open Core.SecpParse (Pair32 Faithful keyCode compactField_value)
variable {sig : Nat → Nat → Vector UInt8 64} {out j k l n o : State} {ok : Bool}

open Core.Legacy (caller)
open VerifySequenceFixture (regs)
open LegacyWriter (AfterVerifier HashCaller MessagePost)
variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {method : UInt8}
  {coins : List Coin} {block : BtcLean.Block} {sign pub : Script.Token}
  {x z p entry final : State}

open Short (Readback)

open Spend.LegacyHashExample Core.SecpParse

/-- The public script execution and its reached state both report
false on the same selected input, with a restored caller and status two. -/
def Rejection (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (f : Fixture) : Prop :=
  Script.scriptCheck .none allCoins 2 f.tx = false ∧
    ∃ a b p q, StrictFields f.signature.data.dropLast a b p q ∧
      PublicAll encode sig f.tx 2 f.input f.coin f.hash f.signature f.key a b p q false ∧
      ∃ final, AllReturn encode sig f.tx 2 f.coin f.hash f.signature.data f.key.data a b p q
        false final ∧ Readback false final

/-- The full SIGHASH_ALL path reaches an actual false return for
a fixture whose independent check rejects a strict encoding. -/
theorem rejection {f : Fixture} (rep : Faithful encode sig) (fields : BadScalarFields f)
    (test : Script.scriptCheck .none allCoins 2 f.tx = false) :
    Rejection encode sig f := by
  obtain ⟨⟨_, weight, member⟩, ordered, spent, good, strict, last, _, _⟩ := fields
  have run := reachEncodedAll_of_weight rep weight member ordered f.selected spent f.seq
    f.pk f.size f.same f.good good last strict
  dsimp only at run
  rw [test] at run
  exact ⟨test, run⟩

/-- Two zero payloads, a scalar equal to the group order and either
oversized field reach false at the original caller with one faithful
representation of the opaque key and signature objects. -/
theorem rejectedExamples :
    Rejection pointBytes pairBytes zeroAll ∧ Rejection pointBytes pairBytes orderAll ∧
    Rejection pointBytes pairBytes wideFirstAll ∧ Rejection pointBytes pairBytes wideSecondAll :=
  ⟨rejection faithful_example zeroAll_fields zeroAll_rejects,
    rejection faithful_example orderAll_fields orderAll_rejects,
    rejection faithful_example wideFirstAll_fields wideFirstAll_rejects,
    rejection faithful_example wideSecondAll_fields wideSecondAll_rejects⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
