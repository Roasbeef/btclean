import BtcLean.Impl.ISA.X86.VerifyUnlockPairReturn
import BtcLean.Impl.ISA.X86.VerifyUnlockResultSigned

/-!
  # Public x86-64 VerifyScript for paired missing-output SINGLE inputs

  The independent rule fixes the expected bit. The linked caller
  receives it from verification, updates the Script stack, and
  returns after the corresponding destructor path.

  Checked claims:
  * Every admitted verification return continues to the same public verdict.
  * The weighted input theorem includes the five concrete service responses.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

variable {epilogue : Option State}

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload reader headers)
open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
open Eval.Checker
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z back t d y q req w done alloc next : State} {ok : Bool}
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)

variable {left right : List UInt8} {k out : State} {copy : CheckerCopy}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {coins : List Coin}
  {method : UInt8} {block : BtcLean.Block} {sign pub : Script.Token}

/-- Every reached verifier outcome continues through the actual
checker and helper to a public return for the same outcome. -/
def PublicAfter [supplied : Core.CallerMemory (BitVec 64)]
    (hash signature key : List UInt8) (ptr address array : Word)
    (method : UInt8) (v u t y : State) (ok : Bool) (deep : Bool := false) : Prop :=
  ∀ z, VerifierResult y z ok → ∃ out,
    PairReturn hash signature key ptr address array v u out
      (some (ResultCopy hash signature key ptr address array method v u t z)) ok deep

/-- A checker returning to the matched comparison path with either
result reaches the public verdict and matching error word. -/
theorem LegacyHashReturn.publicAfter {fresh : Word} {call result : State}
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method
      v u t d y epilogue)
    (equal : AtEqualVerify (supplied := Core.Legacy.caller tx i coin)
      hash signature key ptr address array fresh call result v)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (good : Spend.HasKeyShape key) (ok : Bool) :
    PublicAfter (supplied := Core.Legacy.caller tx i coin)
      hash signature key ptr address array method v u t y ok epilogue.isSome := by
  let _ := Core.Legacy.caller tx i coin
  intro z returned
  obtain ⟨_, exit⟩ := h.resultExit returned size bound good
  exact exit.publicResult equal size

/-- The original caller reaches the hash result, all five admitted
crypto replies and the checked public return for this selected input. -/
def PublicSingle (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (sign pub : Script.Token) (method : UInt8) (left right : List UInt8) (verdict : Bool) : Prop :=
  let _ := Core.Legacy.caller tx i coin
  ComparedThrough input.scriptSig.code.val hash sign.data pub.data
    (fun array ptr address _ target u => ∃ t d y k,
      LegacyHashReturn tx i coin hash sign.data pub.data ptr address array method target u t d y ∧
      PairChecked encode sig sign.data pub.data left right y k ∧
      AfterPair encode sig pub.data left right y verdict ∧
      (∃ z, VerifiedTrace encode sig sign.data pub.data left right y k z verdict) ∧
      PublicAfter hash sign.data pub.data ptr address array method target u t y verdict)

/-- For a matching key and two full-width, in-range fields with
nonzero initial bytes, the linked missing-output SINGLE path returns
the independent Script verdict, whether verification succeeds or fails. -/
theorem reachPublicPair_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32)
    (missing : tx.body.outputs.val.length ≤ i)
    (pair : Pair32 sign.data.dropLast left right)
    (first : left.head? ≠ some 0) (second : right.head? ≠ some 0)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    PublicSingle encode sig tx i input coin hash sign pub method left right
      (Script.scriptCheck .none coins i tx) := by
  let _ := Core.Legacy.caller tx i coin
  apply (reachVerifiedPair_of_weight rep weight member ordered selected spent seq pk size
    same shape good last single missing pair first second lo hi).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨t, d, y, k, route, ran, suffix, trace, _⟩
  exact ⟨t, d, y, k, route, ran, suffix, trace,
    route.publicAfter site.prior size (seq.bounds sign (by simp)).2 shape _⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
