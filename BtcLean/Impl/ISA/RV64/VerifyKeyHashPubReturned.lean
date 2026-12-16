import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubVerifySingle
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubResult
import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanReady

/-!
  # The verifier result in the RV64 interpreter

  The signature checker and its caller return to the original
  CHECKSIG instruction stream. The continuation sees exactly the
  byte that the helper wrote and the storage freed by EQUALVERIFY.

  Checked claims:
  * Each verifier result leads through the sized deletion and both returns.
  * The interpreter sees the expected bit with the one-byte slot available.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open BtcLean.Secp256k1
open Core.SecpParse (KeyResult keyResult keyCode keyOutput keyOutput_length ZeroResult zero)
open VerifySequenceFixture (readable writable executable)

variable {encode : Point → Vector UInt8 64} {output : List UInt8} {code : Nat}

open Core.SequencePool (signatureBuffer)
variable {a b c out : State}

open Core.SecpParse (Pair32 CompactResult compactCode compactOutput)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {left right body : List UInt8} {p z y x d e f g : State}

open Core.SecpParse (compactResult NormalizeResult VerifyResult Faithful)
variable {sig : Nat → Nat → Vector UInt8 64} {pairBytes normBytes keyBytes : List UInt8}

open Core.SecpParse (normalizeResult normalizeCode verifyCode verifyResult)
variable {j k l n o z' : State} {ok : Bool} {site link : Word} {image : Array (BitVec 8)}

open Core.Legacy (caller)
open Spend.LegacyHashExample (signedSingle signedCoins signedSingle_fields
  signedSingle_fields32 signedSingle_accepts signedSingle_digests)

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {method : UInt8}
  {coins : List Coin} {block : BtcLean.Block} {sign pub : Script.Token} {verdict : Bool}

open Core.SequencePool (headers payload)

variable {next : Word → Word → Word → State → Prop}

/-- From the original two pushes, every admissible verification run
reaches the interpreter with the same result and continues from there. -/
def VerifiedThrough (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (sign pub : Script.Token) (method : UInt8) (left right : List UInt8) (verdict : Bool)
    (next : Word → Word → Word → State → Prop) : Prop :=
  let _ := caller tx i coin
  CheckSigThrough input.scriptSig.code.val hash sign.data pub.data fun ptr address array s =>
    ∃ t w x v p,
      SingleAt tx i coin hash sign.data pub.data method verdict ptr address array s t w x ∧
      VerifiedPair encode sig sign.data pub.data left right x v p verdict ∧
      ∀ n o, VerifiedRun encode sig sign.data pub.data left right x v p n o verdict →
        ∃ u z, CheckerRelease sign.data.length w.regs o u ∧ HelperReturned verdict t u z ∧
          AtResult hash sign.data pub.data ptr address array verdict z ∧ next ptr address array z

/-- After the parser and verification calls, both checked returns reach
CHECKSIG with the original four slots and room for a Boolean byte. -/
theorem VerifiedSingle.finish
    (run : VerifiedSingle encode sig tx i input coin hash sign pub method left right verdict)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (size : hash.length = 20)
    (step : let _ := caller tx i coin
            ∀ {ptr address array z}, array = headers 4 →
              Core.Heap.Fresh (retained ptr address array sign.data pub.data)
                permissions.readable permissions.writable 0 0 (payload 2) 1 →
              AtResult hash sign.data pub.data ptr address array verdict z →
              next ptr address array z) :
    VerifiedThrough encode sig tx i input coin hash sign pub method left right verdict next := by
  let _ := caller tx i coin
  unfold VerifiedSingle at run
  unfold VerifiedThrough
  dsimp only at run ⊢
  unfold CheckSigThrough at run ⊢
  apply OperandsThrough.extend run
  rintro ptr address array fresh out z cmp after prior _ origin _ _ _ _ _
    ⟨d, e, s, test, pass, path, entry, t, w, x, v, p, route, verified⟩
  refine ⟨d, e, s, test, pass, path, entry, t, w, x, v, p, route, verified, ?_⟩
  intro n o actual
  obtain ⟨a, b, c, _, checker, grant, copy, call, _, post, start, _⟩ := route
  obtain ⟨pos, bound⟩ := seq.bounds sign (by simp)
  have kb := (seq.bounds pub (by simp)).2
  have back := actual.1
  obtain ⟨u, y, release, ret, result⟩ := verified.1.1.result checker grant copy call post start
    size pos bound back.pc back.restored back.frame verdict back.result
  exact ⟨u, y, release, ret, result,
    step (origin.reuse bound kb).1 (origin.booleanSpace bound kb) result⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
