import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubExit

/-!
  # The selected RV64 P2PKH result for a parsed SINGLE signature

  The independent Script rule selects the public bit. The witness
  uses the same CHECKSIG run and the reached public return, including
  the interpreter byte and the caller's status word.

  Checked claims:
  * All admissible replies lead to the Script verdict under the stated encoding bounds.
  * One such execution reaches the public return and exposes both result fields.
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
open BtcLean.Impl.ISA.SpendImages
open VerifySequenceFixture (live regs)
open VerifyWitness (sp)
open Verify (templateLow)
open Tokenizer (Keeps)

variable {final : State}

/-- A single chain of hash, verification, interpreter and public
returns exposes the verdict and status of the original caller. -/
structure SinglePairResult (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (coin : Coin) (hash signature key : List UInt8)
    (method : UInt8) (left right : List UInt8) (verdict : Bool) (final : State) : Prop where
  /-- The verifier run and the public exit meet at the same checked helper return. -/
  path : let _ := caller tx i coin
         ∃ ptr address array s z,
           VerifiedAt encode sig tx i coin hash signature key method left right verdict
             ptr address array s z ∧
           z.pc = coreRV64EvalScriptBase + 7352 ∧ z.regs 10 = 1 ∧
           readLE z.mem (Verify.child sp + 202) 1 = (if verdict then 1 else 0) ∧
           PairExit hash signature key ptr address array verdict z final
  /-- The public result agrees with the helper byte, and the caller frame is restored. -/
  result : final.pc = 0x6200 ∧ GetOp.Restored regs final.regs ∧
    final.regs 10 = (if verdict then 1 else 0) ∧
    (readLE final.mem 0x4000 4).truncate 32 = (if verdict then 0 else 2)

/-- One sequence of admitted crypto replies leads to the actual RV64
return with x10 equal to the computed verdict and a matching error word. -/
theorem PublicSingle.witness
    (h : PublicSingle encode sig tx i input coin hash sign pub method left right verdict) :
    ∃ final, SinglePairResult encode sig tx i coin hash sign.data pub.data method left right
      verdict final ∧ final.pc = 0x6200 ∧ GetOp.Restored regs final.regs ∧
      final.regs 10 = (if verdict then 1 else 0) ∧
      (readLE final.mem 0x4000 4).truncate 32 = (if verdict then 0 else 2) := by
  let _ := caller tx i coin
  obtain ⟨ptr, address, array, s, z, trace, pc, success, bit, final, exit⟩ :=
    VerifiedThrough.witness h
  exact ⟨final, ⟨⟨ptr, address, array, s, z, trace, pc, success, bit, exit⟩, exit.2⟩, exit.2⟩

/-- For a matching key and two full-width in-range fields with nonzero
initial bytes, the missing-output SINGLE path returns the independent
Script verdict, including both successful and failed verification. -/
theorem reachPublicPair_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32) (missing : tx.body.outputs.val.length ≤ i)
    (pair : Pair32 sign.data.dropLast left right)
    (first : left.head? ≠ some 0) (second : right.head? ≠ some 0)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    PublicSingle encode sig tx i input coin hash sign pub method left right
      (Script.scriptCheck .none coins i tx) :=
  (reachVerifiedPair_of_weight rep weight member ordered selected spent seq pk size same shape
    good last single missing pair first second lo hi).toPublic seq size

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
