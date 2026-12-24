import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubPairTrace
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubWitness
import BtcLean.Impl.ISA.Spend.LegacyHashSignedPair

/-!
  # Two parsed objects for a selected P2PKH spend on RV64

  Reuse the reached hash caller, its signature allocation and the
  independent test at that return. This keeps both parser results
  on the same path as the spent coin and the selected input.

  Checked claims:
  * For the two full-width scalar fields, all three calls reach a successful DER return.
  * The signed third input gives a concrete return with the original key and scalars.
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

open Core.Legacy (caller)
open Spend.LegacyHashExample (signedSingle signedCoins signedSingle_fields
  signedSingle_fields32 signedSingle_accepts signedSingle_digests)

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {method : UInt8}
  {coins : List Coin} {block : BtcLean.Block} {sign pub : Script.Token} {verdict : Bool}

/-- The selected hash invocation and verifier calls form a single continuation. -/
def ParsedSingle (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (sign pub : Script.Token) (method : UInt8) (left right : List UInt8) (verdict : Bool) :
    Prop :=
  let _ := caller tx i coin
  CheckSigThrough input.scriptSig.code.val hash sign.data pub.data fun ptr address array s =>
    ∃ u w x v t,
      SingleAt tx i coin hash sign.data pub.data method verdict ptr address array s u w x ∧
      PairChecked encode sig sign.data pub.data left right x v t

/-- Every reached hash invocation with a parsed key and two in-range,
full-width integers admits all three calls and the checked DER return. -/
theorem parseSingle
    (run : CheckSigThrough (supplied := caller tx i coin) input.scriptSig.code.val hash
      sign.data pub.data (SingleReturned tx i coin hash sign.data pub.data method verdict))
    (rep : Faithful encode sig) (size : hash.length = 20) (shape : Spend.HasKeyShape pub.data)
    (limit : sign.data.length ≤ 520) (good : Spend.keyParses pub.data = true)
    (pair : Pair32 sign.data.dropLast left right)
    (first : left.head? ≠ some 0) (second : right.head? ≠ some 0)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    ParsedSingle encode sig tx i input coin hash sign pub method left right verdict := by
  let _ := caller tx i coin
  apply run.extend
  rintro ptr address array s _ ⟨u, w, a, b, c, x, byte, entry, grant, copy, call, path, post,
    resumed, test⟩
  obtain ⟨v, t, paired⟩ :=
    resumed.after.parsePair rep size shape limit good pair first second lo hi
  exact ⟨u, w, x, v, t, ⟨a, b, c, byte, entry, grant, copy, call, path, post, resumed, test⟩,
    paired⟩

/-- A selected input with a missing SINGLE output and these two
parsed fields reaches the verifier carrying the original Script test. -/
theorem reachParsedPair_of_weight (rep : Faithful encode sig)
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
    ParsedSingle encode sig tx i input coin hash sign pub method left right
      (Script.scriptCheck .none coins i tx) :=
  parseSingle (reachSingle_of_weight weight member ordered selected spent seq pk size same
    shape last single missing) rep size shape (seq.bounds sign (by simp)).2 good
    pair first second lo hi

/-- The signed third input reaches the verifier with status one and
both original objects, with the same expected test as Script. -/
theorem signedPair (rep : Faithful encode sig) :
    let f := signedSingle
    ∃ left right ptr address array s u w x v t out,
      Pair32 f.signature.data.dropLast left right ∧
      SingleAt f.tx 2 f.coin f.hash f.signature.data f.key.data 0x83 true
        ptr address array s u w x ∧
      PairRun encode sig f.signature.data f.key.data left right x v t out ∧
      out.pc = coreRV64PubKeyVerifyBase + 140 ∧ out.regs 10 = 1 ∧
      KeyResult encode f.key.data 1 (ShaReply.argument out.mem pubObject 64) ∧
      CompactResult sig (left ++ right) 1 (ShaReply.argument out.mem sigObject 64) ∧
      Script.scriptCheck .none signedCoins 2 f.tx = true := by
  intro fixture
  let _ := caller fixture.tx 2 fixture.coin
  obtain ⟨l, r, pair, first, second, lo, hi⟩ := signedSingle_fields32
  have run := parseSingle (input := fixture.input) (sign := fixture.signature)
    (pub := fixture.key) signedSingle_digests.2.2.1 rep fixture.size fixture.good
    (fixture.seq.bounds fixture.signature (by simp)).2 signedSingle_fields.1.1
    pair first second lo hi
  obtain ⟨ptr, address, array, s, u, w, x, v, t, prefixRun, paired⟩ :=
    CheckSigThrough.witness (supplied := caller fixture.tx 2 fixture.coin) run
  obtain ⟨out, actual⟩ := paired.witness
  refine ⟨l, r, ptr, address, array, s, u, w, x, v, t, out, pair, prefixRun, actual, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, back⟩ := actual
  exact ⟨back.pc, back.ok, back.publicKey, back.scalars, signedSingle_accepts⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
