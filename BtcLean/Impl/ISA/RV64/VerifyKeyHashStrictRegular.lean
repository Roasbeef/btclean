import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictPublic
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeResumed

/-!
  # Strict DER and every regular RV64 signing method

  The original caller, method and returned digest select the
  actual key and signature arguments for each parser response.

  Checked claims:
  * Every admitted verification reaches the independent clear-flags verdict.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Secp256k1
open Core.SecpParse (StrictFields Faithful)
open Core.Legacy (caller)
open LegacyWriter (MessagePost)
open LegacyWriter
open Short (Readback)

set_option maxRecDepth 65536

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {method : UInt8}
  {coins : List Coin} {block : BtcLean.Block} {sign pub : Script.Token}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {hash left right : List UInt8} {pad skip : Nat} {ok : Bool}

/-- The regular hash caller and the original checker use the
same reached digest, measured signature and public continuation. -/
def PublicRegular (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (sign pub : Script.Token) (method : UInt8)
    (left right : List UInt8) (pad skip : Nat) (ok : Bool) : Prop :=
  let _ := caller tx i coin
  Spend.PushSequence input.scriptSig.code.val [sign, pub] ∧
    ∃ size : hash.length = 20,
      Modes.HashThrough tx i coin input hash sign pub method size ok fun entry x =>
        returnedTest x = ok ∧
        ∀ {ptr address array s t w},
          Modes.HashCaller tx i coin hash sign.data pub.data method ptr address array s t w entry →
          Continuation encode sig hash sign.data pub.data left right pad skip ptr address array
            t w x ok

/-- A matching parsed key and any strict DER signature yield the
independent public verdict for every regular mode with flags clear. -/
theorem reachRegular_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (pair : StrictFields sign.data.dropLast left right pad skip) :
    PublicRegular encode sig tx i input coin hash sign pub method left right pad skip
      (Script.scriptCheck .none coins i tx) := by
  let _ := caller tx i coin
  refine ⟨seq, size, ?_⟩
  apply (Modes.reachLegacy_of_weight weight member ordered selected spent seq pk size
    same shape last regular).extend
  intro _ _ _ _ _ _ entry x _ _ post test
  refine ⟨test, ?_⟩
  intro ptr address array s t w history
  obtain ⟨a, b, checker, grant, copy, hashCall⟩ := history.path
  obtain ⟨pos, bound⟩ := seq.bounds sign (by simp)
  have start := post.resume hashCall size shape bound
  obtain ⟨v, p, parsed⟩ := parse start.after rep size shape bound good pair
  have verified := parsed.verified rep start.after size shape pair
  rw [test] at verified
  refine ⟨v, p, verified, ?_⟩
  intro n o actual
  have back := actual.1
  obtain ⟨u, z, release, ret, result⟩ := LegacyWriter.finishChecker verified.1.1 checker grant
    copy hashCall post start size pos bound back.pc back.restored back.frame _ back.result
  obtain ⟨final, exit⟩ := result.publicExit size history.headersAt history.space
  exact ⟨final, u, z, release, ret, result, exit⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
