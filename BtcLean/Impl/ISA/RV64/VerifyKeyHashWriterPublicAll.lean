import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterLegacyAll
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubExit

/-!
  # RV64 VerifyScript after the full method-one signing message

  Keep every admitted hash reply in scope. For the calling checker
  that supplied this exact hash entry, all parser, normalizer and
  verifier replies lead back to the original interpreter and public
  return. The two outcomes differ in both the Boolean and status.

  Checked claims:
  * For in-range full-width fields the actual checker returns the Script test.
  * Both public branches retire with that result and restore the caller.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {signature key : Script.Token}
  {coins : List Coin} {b : BtcLean.Block} {hash : List UInt8} {method : UInt8}
  {P Q : State → State → Prop}
  {verdict : Bool}

open Core.Legacy (inputCount inputPrefix)
open BtcLean.Serialize
variable {size : hash.length = 20}
open Core.SequencePool (signatureBuffer headers payload)
variable {ptr address array : Word} {x y z entry : State}

open BtcLean.Secp256k1
open Core.SecpParse (Faithful Pair32)
open VerifySequenceFixture (regs)
variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {left right : List UInt8} {p n o final : State}

/-- The release, helper return and interpreter byte belong to the
same execution that returned from the signature verifier. -/
def AfterVerifier [supplied : Core.CallerMemory (BitVec 64)]
    (hash signature key : List UInt8) (ptr address array : Word)
    (t w o : State) (verdict : Bool) (final : State) : Prop :=
  ∃ u z, CheckerRelease signature.length w.regs o u ∧ HelperReturned verdict t u z ∧
    AtResult hash signature key ptr address array verdict z ∧
    PairExit hash signature key ptr address array verdict z final

/-- All permitted replies on the ordinary signing path lead to
a checked public return for that checker and that result. -/
def PublicAll (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (signature key : Script.Token) (left right : List UInt8) (verdict : Bool) : Prop :=
  let _ := caller tx i coin
  Spend.PushSequence input.scriptSig.code.val [signature, key] ∧
    ∃ size : hash.length = 20,
      HashThrough tx i coin input hash signature key size verdict fun entry x =>
        returnedTest x = verdict ∧
        ∀ {ptr address array s t w},
          HashCaller tx i coin hash signature.data key.data ptr address array s t w entry →
          ∃ v p, VerifiedPair encode sig signature.data key.data left right x v p verdict ∧
            ∀ n o, VerifiedRun encode sig signature.data key.data left right x v p n o verdict →
              ∃ final, AfterVerifier hash signature.data key.data ptr address array t w o
                verdict final

/-- The ordinary method-one spend returns the clear-flags Script
verdict for a matching parsed key and two in-range full-width
signature fields whose initial bytes are nonzero. -/
theorem reachPublicAll_of_weight (rep : Faithful encode sig)
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (good : Spend.keyParses key.data = true)
    (last : signature.data.getLast? = some 1)
    (pair : Pair32 signature.data.dropLast left right)
    (first : left.head? ≠ some 0) (second : right.head? ≠ some 0)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    PublicAll encode sig tx i input coin hash signature key left right
      (Script.scriptCheck .none coins i tx) := by
  let _ := caller tx i coin
  refine ⟨seq, size, ?_⟩
  apply (reachLegacyAll_of_weight weight member ordered selected spent seq pk size
    same shape last).extend
  intro _ _ _ _ _ _ entry x _ _ post test
  refine ⟨test, ?_⟩
  intro ptr address array s t w history
  obtain ⟨a, b, checker, grant, copy, call⟩ := history.path
  obtain ⟨pos, bound⟩ := seq.bounds signature (by simp)
  have start := post.resume call size shape bound
  obtain ⟨v, p, parsed⟩ := start.after.parsePair rep size shape bound good pair first second lo hi
  have verified := parsed.verified rep start.after size shape pair
  rw [test] at verified
  refine ⟨v, p, verified, ?_⟩
  intro n o actual
  have back := actual.1
  obtain ⟨u, z, release, ret, result⟩ := finishChecker verified.1.1 checker grant copy call
    post start size pos bound back.pc back.restored back.frame _ back.result
  obtain ⟨final, exit⟩ := result.publicExit size history.headersAt history.space
  exact ⟨final, u, z, release, ret, result, exit⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
