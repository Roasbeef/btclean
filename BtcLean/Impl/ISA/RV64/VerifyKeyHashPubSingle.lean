import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubAfter
import BtcLean.Impl.ISA.Spend.KeyHashFailedParse

/-!
  # Public RV64 rejection after a legacy SINGLE hash return

  The input has a matching key hash and a recognized key shape.
  Core reads the selected transaction, computes the missing-output
  digest and then verifies the key and signature. The response
  quantifiers cover both parsers, not just one fixed reply.

  Checked claims:
  * The checked hash return and both parser entries belong to the same execution.
  * Either a failed key parse or an empty signature body leads to public rejection.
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

open Core.SequencePool (signatureBuffer headers reader)
open VerifySequenceFixture (imageIndex executable)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp)
open Verify (child)

variable {a b c out x y z : State} {n : Nat}

open BtcLean.Impl.ISA.SpendImages
open Core.Legacy (caller)
open BtcLean.Secp256k1
open VerifySequenceFixture (live regs)
open Tokenizer (Keeps)

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {sig pub : Script.Token}
  {coins : List Coin} {block : BtcLean.Block} {method : UInt8}
  {encode : Point → Vector UInt8 64} {verdict : Bool}

/-- The hash caller, signature allocation and result belong to the same
checked invocation from the interpreter's CHECKSIG handler. -/
def SingleAt (tx : Tx) (i : Nat) (coin : Coin) (hash signature key : List UInt8)
    (method : UInt8) (verdict : Bool) (ptr address array : Word) (s t w x : State) : Prop :=
  let _ := caller tx i coin
  let digest := Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i method.toUInt32
  ∃ a b c, signature.getLast? = some method ∧
    AtChecker hash signature key ptr address array s t w ∧
    CheckerAllocated hash signature key ptr address array t.regs w a ∧
    CheckerTransferred hash signature key ptr address array t.regs w.regs a b ∧
    AtSignatureHash hash signature key ptr address array t.regs w.regs method b c ∧
    SinglePath tx.body i method c x ∧ HashPost c x digest ∧
    CheckerResumed hash signature key ptr address array t.regs w.regs digest x ∧
    returnedTest x = verdict

/-- The original CHECKSIG execution reaches an exact hash return.
Every admitted parser response returns zero through both callers. -/
def RejectsSingle (encode : Point → Vector UInt8 64) (tx : Tx) (i : Nat)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Script.Token)
    (method : UInt8) (verdict : Bool) : Prop :=
  let _ := caller tx i coin
  CheckSigThrough input.scriptSig.code.val hash signature.data key.data fun ptr address array s =>
    ∃ t w x,
      SingleAt tx i coin hash signature.data key.data method verdict ptr address array s t w x ∧
      RejectsParse encode signature.data key.data x ∧
      RejectedAfter hash signature.data key.data ptr address array t w x verdict

/-- With flags clear and a missing SINGLE output, the selected
input's Script check and RV64 VerifyScript both reject a matching
key of recognized shape if SEC1 fails or the DER body is empty. -/
theorem rejectSingle_of_weight (encode : Point → Vector UInt8 64)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32) (missing : tx.body.outputs.val.length ≤ i)
    (bad : Spend.keyParses pub.data = false ∨ sig.data.dropLast = []) :
    Script.scriptCheck .none coins i tx = false ∧
      RejectsSingle encode tx i input coin hash sig pub method
        (Script.scriptCheck .none coins i tx) := by
  let _ := caller tx i coin
  have failed : Spend.keyParses pub.data = false ∨
      Spend.signatureParses sig.data.dropLast = false :=
    bad.imp_right fun empty => by rw [empty]; rfl
  have verdict := Spend.scriptCheck_failedParse ordered selected spent seq pk size failed
  have reached := reachSingle_of_weight weight member ordered selected spent seq pk size same
    shape last single missing
  refine ⟨verdict, ?_⟩
  rw [verdict] at reached ⊢
  unfold RejectsSingle
  dsimp only
  unfold CheckSigThrough at reached ⊢
  apply OperandsThrough.extend reached
  rintro ptr address array fresh out z cmp after prior _ origin _ _ _ _ _
    ⟨d, e, s, test, pass, path, entry, t, w, a, b, c, x, byte, checker, grant, copy, call,
      run, post, start, expected⟩
  obtain ⟨pos, bound⟩ := seq.bounds sig (by simp)
  have arr := (origin.reuse bound (seq.bounds pub (by simp)).2).1
  exact ⟨d, e, s, test, pass, path, entry, t, w, x,
    ⟨a, b, c, byte, checker, grant, copy, call, run, post, start, expected⟩,
    start.after.rejectParse encode size shape bound bad,
    checker.rejectedAfter grant copy call post start size pos bound arr⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
