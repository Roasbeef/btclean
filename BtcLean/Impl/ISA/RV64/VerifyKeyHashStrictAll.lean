import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictPublic

/-!
  # Strict DER and the RV64 ordinary digest

  Every strict signature takes its measured parser path.
  The full signing stream supplies the digest and
  the caller observes the independent result with flags clear.

  Checked claims:
  * All scalar widths and values reach an actual public verdict.
  * Every response sequence gives the same Boolean and status.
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

/-- The method-one hash caller and the original checker use the
same reached digest, measured signature and public continuation. -/
def PublicAll (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (sign pub : Script.Token) (left right : List UInt8) (pad skip : Nat) (ok : Bool) : Prop :=
  let _ := caller tx i coin
  Spend.PushSequence input.scriptSig.code.val [sign, pub] ∧
    ∃ size : hash.length = 20,
      LegacyWriter.HashThrough tx i coin input hash sign pub size ok fun entry x =>
        returnedTest x = ok ∧
        ∀ {ptr address array s t w},
          HashCaller tx i coin hash sign.data pub.data ptr address array s t w entry →
          Continuation encode sig hash sign.data pub.data left right pad skip ptr address array
            t w x ok

/-- A matching parsed key and any strict DER signature yield the
independent public verdict on the SIGHASH_ALL path with flags clear. -/
theorem reachAll_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some 1)
    (pair : StrictFields sign.data.dropLast left right pad skip) :
    PublicAll encode sig tx i input coin hash sign pub left right pad skip
      (Script.scriptCheck .none coins i tx) := by
  let _ := caller tx i coin
  refine ⟨seq, size, ?_⟩
  apply (LegacyWriter.reachLegacyAll_of_weight weight member ordered selected spent seq pk size
    same shape last).extend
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

/-- The returned state belongs to a single chain from the selected
hash through the measured parser, verifier and caller. -/
def AllReturn (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (coin : Coin) (hash signature key left right : List UInt8)
    (pad skip : Nat) (ok : Bool) (final : State) : Prop :=
  let _ := caller tx i coin
  ∃ ptr address array s t w entry x,
    HashCaller tx i coin hash signature key ptr address array s t w entry ∧
    SelectedHash tx i coin hash signature 1 entry ∧ localTest entry = ok ∧
    MessagePost entry x (Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i 1) ∧
    returnedTest x = ok ∧
    Exit encode sig hash signature key left right pad skip ptr address array t w x ok final

/-- A complete ordinary signing and verification path witnesses the
selected public return with the original caller, Boolean and status. -/
theorem PublicAll.witness
    (h : PublicAll encode sig tx i input coin hash sign pub left right pad skip ok) :
    ∃ final, AllReturn encode sig tx i coin hash sign.data pub.data left right pad skip ok
      final ∧ Readback ok final := by
  let _ := caller tx i coin
  obtain ⟨seq, _, run⟩ := h
  obtain ⟨ptr, address, array, s, t, w, entry, x, history, origin, check, post, test, next⟩ :=
    CheckSigThrough.witness (supplied := caller tx i coin) (run.withCaller seq)
  obtain ⟨final, exit, result⟩ := (next history).witness
  exact ⟨final, ⟨ptr, address, array, s, t, w, entry, x, history, origin, check, post, test,
    exit⟩, result⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
