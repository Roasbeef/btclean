import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubOutcome
import BtcLean.Impl.ISA.Spend.LegacyHashInvalidPair

/-!
  # Two parsed P2PKH spends at the RV64 public return

  The key, commitment and hash type are the same. Both signatures
  parse. The third input has no matching output and the verified
  ECDSA bit distinguishes the two public returns.

  Checked claims:
  * The signed input returns one and clears the error word.
  * The other signature reaches the same public address with zero and error two.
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

open Spend.LegacyHashExample (invalidSingle invalidCoins invalidSingle_fields invalidSingle_fields32
  invalidSingle_member invalidSingle_rejects)
open private sampleBlock from BtcLean.Impl.ISA.Spend.LegacyHashParsedSignature

/-- For the signed third input the independent Script verdict is true.
All admitted calls agree, and a linked RV64 run returns one and status zero. -/
theorem signedAccepted (rep : Faithful encode sig) :
    let f := signedSingle
    Script.scriptCheck .none signedCoins 2 f.tx = true ∧
      ∃ l r, Pair32 f.signature.data.dropLast l r ∧
        PublicSingle encode sig f.tx 2 f.input f.coin f.hash f.signature f.key 0x83 l r true ∧
        ∃ final, SinglePairResult encode sig f.tx 2 f.coin f.hash f.signature.data
          f.key.data 0x83 l r true final ∧ final.pc = 0x6200 ∧
          GetOp.Restored regs final.regs ∧ final.regs 10 = 1 ∧
          (readLE final.mem 0x4000 4).truncate 32 = 0 := by
  intro fixture
  obtain ⟨⟨key, _⟩, last, single, missing⟩ := signedSingle_fields
  obtain ⟨l, r, pair, first, second, lo, hi⟩ := signedSingle_fields32
  have weight : sampleBlock.WeightWithinLimit := by decide +kernel
  have member : signedSingle.tx ∈ sampleBlock.txs.val := .head _
  have spent : signedCoins[2]? = some fixture.coin := rfl
  have run := reachPublicPair_of_weight rep weight member rfl fixture.selected spent
    fixture.seq fixture.pk fixture.size fixture.same fixture.good key last single missing
    pair first second lo hi
  rw [signedSingle_accepts] at run
  exact ⟨signedSingle_accepts, l, r, pair, run, run.witness⟩

/-- With the same commitment and two parsed fields, the second example
fails ECDSA. Its verified public return has the corresponding error. -/
theorem invalidRejected (rep : Faithful encode sig) :
    let f := invalidSingle
    Script.scriptCheck .none invalidCoins 2 f.tx = false ∧
      ∃ l r, Pair32 f.signature.data.dropLast l r ∧
        PublicSingle encode sig f.tx 2 f.input f.coin f.hash f.signature f.key 0x83 l r false ∧
        ∃ final, SinglePairResult encode sig f.tx 2 f.coin f.hash f.signature.data
          f.key.data 0x83 l r false final ∧ final.pc = 0x6200 ∧
          GetOp.Restored regs final.regs ∧ final.regs 10 = 0 ∧
          (readLE final.mem 0x4000 4).truncate 32 = 2 := by
  intro fixture
  obtain ⟨block, weight, member⟩ := invalidSingle_member
  obtain ⟨⟨key, _⟩, last, single, missing, _, _⟩ := invalidSingle_fields
  obtain ⟨l, r, pair, first, second, lo, hi⟩ := invalidSingle_fields32
  have spent : invalidCoins[2]? = some fixture.coin := rfl
  have run := reachPublicPair_of_weight rep weight member rfl fixture.selected spent
    fixture.seq fixture.pk fixture.size fixture.same fixture.good key last single missing
    pair first second lo hi
  rw [invalidSingle_rejects] at run
  exact ⟨invalidSingle_rejects, l, r, pair, run, run.witness⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
