import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictPublic
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubOutcome

/-!
  # Strict DER and the RV64 missing-output SINGLE digest

  Every strict signature takes its measured parser path.
  The missing-output branch supplies the digest and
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

/-- The missing-output hash and verifier return belong to the same
checked invocation of the selected interpreter input. -/
def PublicSingle (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (sign pub : Script.Token) (method : UInt8) (left right : List UInt8)
    (pad skip : Nat) (ok : Bool) : Prop :=
  let _ := caller tx i coin
  CheckSigThrough input.scriptSig.code.val hash sign.data pub.data fun ptr address array s =>
    ∃ t w x,
      SingleAt tx i coin hash sign.data pub.data method ok ptr address array s t w x ∧
      Continuation encode sig hash sign.data pub.data left right pad skip ptr address array
        t w x ok

/-- Strict signatures with a matching parsed key and missing
SINGLE output reach the public clear-flags verdict for every reply. -/
theorem reachSingle_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32) (missing : tx.body.outputs.val.length ≤ i)
    (pair : StrictFields sign.data.dropLast left right pad skip) :
    PublicSingle encode sig tx i input coin hash sign pub method left right pad skip
      (Script.scriptCheck .none coins i tx) := by
  let _ := caller tx i coin
  have run := KeyHash.reachSingle_of_weight weight member ordered selected spent seq pk size
    same shape last single missing
  unfold PublicSingle
  dsimp only at run ⊢
  unfold CheckSigThrough at run ⊢
  apply OperandsThrough.extend run
  rintro ptr address array fresh out z cmp after prior _ origin _ _ _ _ _
    ⟨d, e, s, test, pass, path, site, t, w, a, b, entry, x, byte, checker, grant, copy, hashCall,
      route, post, start, agrees⟩
  obtain ⟨pos, bound⟩ := seq.bounds sign (by simp)
  have kb := (seq.bounds pub (by simp)).2
  obtain ⟨v, p, parsed⟩ := parse start.after rep size shape bound good pair
  have verified := parsed.verified rep start.after size shape pair
  rw [agrees] at verified
  refine ⟨d, e, s, test, pass, path, site, t, w, x,
    ⟨a, b, entry, byte, checker, grant, copy, hashCall, route, post, start, agrees⟩,
    v, p, verified, ?_⟩
  intro n o actual
  have back := actual.1
  obtain ⟨u, y, release, ret, result⟩ :=
    verified.1.1.result checker grant copy hashCall post start size pos bound
      back.pc back.restored back.frame _ back.result
  obtain ⟨final, exit⟩ :=
    result.publicExit size (origin.reuse bound kb).1 (origin.booleanSpace bound kb)
  exact ⟨final, u, y, release, ret, result, exit⟩

/-- The concrete SINGLE digest return precedes the checked verification
run and the public interpreter exit for the same selected input. -/
def SingleReturn (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (coin : Coin) (hash signature key : List UInt8) (method : UInt8)
    (left right : List UInt8) (pad skip : Nat) (ok : Bool) (final : State) : Prop :=
  let _ := caller tx i coin
  ∃ ptr address array s t w x,
    SingleAt tx i coin hash signature key method ok ptr address array s t w x ∧
    Exit encode sig hash signature key left right pad skip ptr address array t w x ok final

/-- The admitted replies give one checked public SINGLE return,
including the restored caller and both reported result fields. -/
theorem PublicSingle.witness
    (h : PublicSingle encode sig tx i input coin hash sign pub method left right pad skip ok) :
    ∃ final, SingleReturn encode sig tx i coin hash sign.data pub.data method left right pad
      skip ok final ∧ Readback ok final := by
  let _ := caller tx i coin
  obtain ⟨ptr, address, array, s, t, w, x, route, next⟩ :=
    CheckSigThrough.witness (supplied := caller tx i coin) h
  obtain ⟨final, exit, result⟩ := next.witness
  exact ⟨final, ⟨ptr, address, array, s, t, w, x, route, exit⟩, result⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
