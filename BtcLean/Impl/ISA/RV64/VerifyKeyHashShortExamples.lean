import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortStrict
import BtcLean.Impl.ISA.Spend.LegacyHashShortVerdict

/-!
  # RV64 public results for sign padding and one-byte fields

  Both examples have the same signing message and parsed key.
  Only the original DER and its measured length change. The public
  return includes the result register and the caller's status word.

  Checked claims:
  * The high-S signature returns true and status zero.
  * The pair of ones reaches ECDSA, then returns false and status two.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short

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

open Core.SecpParse (Pair32 Faithful keyCode compactField_value)
variable {sig : Nat → Nat → Vector UInt8 64} {out j k l n o : State} {ok : Bool}

open Core.Legacy (caller)
open VerifySequenceFixture (regs)
open LegacyWriter (AfterVerifier HashCaller MessagePost)
variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {method : UInt8}
  {coins : List Coin} {block : BtcLean.Block} {sign pub : Script.Token}
  {x z p entry final : State}

open Spend.LegacyHashExample

/-- The original strict signature supplies the two measured fields.
The run and its witness give the public Boolean and status. -/
def Example (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (f : Fixture) (ok : Bool) : Prop :=
  Script.scriptCheck .none allCoins 2 f.tx = ok ∧
    ∃ a b p q, ShortPair f.signature.data.dropLast a b p q ∧
      PublicAll encode sig f.tx 2 f.input f.coin f.hash f.signature f.key a b p q ok ∧
      ∃ final, AllReturn encode sig f.tx 2 f.coin f.hash f.signature.data f.key.data a b p q
        ok final ∧ Readback ok final

private theorem exampleOf {f : Fixture} (rep : Faithful encode sig)
    (fields : ShortAllFields f) (test : Script.scriptCheck .none allCoins 2 f.tx = ok) :
    Example encode sig f ok := by
  obtain ⟨⟨_, weight, member⟩, ordered, spent, good, passed, strict, last, _, _⟩ := fields
  have run := reachStrictAll_of_weight rep weight member ordered f.selected spent f.seq f.pk
    f.size f.same f.good good last strict passed
  dsimp only at run
  rw [test] at run
  exact ⟨test, run⟩

/-- The original measured sign byte is removed and verification succeeds. -/
theorem paddedAllAccepted (rep : Faithful encode sig) :
    Example encode sig paddedAll true :=
  exampleOf rep paddedAll_fields paddedAll_accepts

/-- Both single-byte fields parse before verification fails. -/
theorem tinyAllRejected (rep : Faithful encode sig) :
    Example encode sig tinyAll false :=
  exampleOf rep tinyAll_fields tinyAll_rejects

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short
