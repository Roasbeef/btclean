import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubVerifyTrace

/-!
  # The selected P2PKH signature result on RV64

  The signed input and the generic statement share the same
  post-hash invocation. Every admissible service response returns
  the original Script verdict to the signature checker.

  Checked claims:
  * The selected input's verification bit agrees with the independent Script result.
  * The signed third input reaches the actual checker with x10 equal to one.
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

/-- The original interpreter reaches the hash return and the verifier
returns its signature bit for every combination of admitted replies. -/
def VerifiedSingle (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (sign pub : Script.Token) (method : UInt8) (left right : List UInt8) (verdict : Bool) :
    Prop :=
  let _ := caller tx i coin
  CheckSigThrough input.scriptSig.code.val hash sign.data pub.data fun ptr address array s =>
    ∃ u w x v t,
      SingleAt tx i coin hash sign.data pub.data method verdict ptr address array s u w x ∧
      VerifiedPair encode sig sign.data pub.data left right x v t verdict

/-- The service-independent check at the hash return is the actual bit
returned to the checker by the subsequent five-call verification. -/
theorem ParsedSingle.verified
    (run : ParsedSingle encode sig tx i input coin hash sign pub method left right verdict)
    (rep : Faithful encode sig) (size : hash.length = 20)
    (shape : Spend.HasKeyShape pub.data) (pair : Pair32 sign.data.dropLast left right) :
    VerifiedSingle encode sig tx i input coin hash sign pub method left right verdict := by
  let _ := caller tx i coin
  unfold ParsedSingle at run
  apply CheckSigThrough.extend run
  rintro ptr address array s _ ⟨u, w, x, v, t, route, parsed⟩
  refine ⟨u, w, x, v, t, route, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, start, test⟩ := route
  rw [← test]
  exact parsed.verified rep start.after size shape pair

/-- For two in-range full-width scalar fields, the verifier returns
the selected Script verdict under the missing-output SINGLE conditions. -/
theorem reachVerifiedPair_of_weight (rep : Faithful encode sig)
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
    VerifiedSingle encode sig tx i input coin hash sign pub method left right
      (Script.scriptCheck .none coins i tx) :=
  (reachParsedPair_of_weight rep weight member ordered selected spent seq pk size same shape
    good last single missing pair first second lo hi).verified rep size shape pair

/-- The signed third input witnesses the five responses and a checked
return with the same true bit as the independent Script check. -/
theorem signedVerified (rep : Faithful encode sig) :
    let f := signedSingle
    ∃ left right ptr address array s u w x v t n o,
      Pair32 f.signature.data.dropLast left right ∧
      SingleAt f.tx 2 f.coin f.hash f.signature.data f.key.data 0x83 true
        ptr address array s u w x ∧
      VerifiedRun encode sig f.signature.data f.key.data left right x v t n o true ∧
      o.pc = coreRV64CheckECDSASignatureBase + 342 ∧ o.regs 10 = 1 ∧
      GetOp.Restored v.regs o.regs ∧ PubWrites x.mem o.mem ∧
      Script.scriptCheck .none signedCoins 2 f.tx = true := by
  intro fixture
  let _ := caller fixture.tx 2 fixture.coin
  obtain ⟨l, r, pair, first, second, lo, hi⟩ := signedSingle_fields32
  have run := parseSingle (input := fixture.input) (sign := fixture.signature)
    (pub := fixture.key) signedSingle_digests.2.2.1 rep fixture.size fixture.good
    (fixture.seq.bounds fixture.signature (by simp)).2 signedSingle_fields.1.1
    pair first second lo hi
  have verified := run.verified rep fixture.size fixture.good pair
  obtain ⟨ptr, address, array, s, u, w, x, v, t, prefixRun, full⟩ :=
    CheckSigThrough.witness (supplied := caller fixture.tx 2 fixture.coin) verified
  obtain ⟨n, o, actual⟩ := full.witness
  have back := actual.1
  exact ⟨l, r, ptr, address, array, s, u, w, x, v, t, n, o, pair, prefixRun, actual,
    back.pc, back.result, back.restored, back.frame, signedSingle_accepts⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
