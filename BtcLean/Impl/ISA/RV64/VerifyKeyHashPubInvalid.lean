import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubRefusal
import BtcLean.Impl.ISA.Spend.LegacyHashInvalidPair

/-!
  # A parsed signature fails at the RV64 public return

  The key matches the P2PKH commitment. The two parsed signature
  fields are in range. Verification fails on the missing-output
  digest and the empty vector reaches VerifyScript.

  Checked claims:
  * Every admitted sequence of replies leads to the public rejection.
  * A concrete run returns zero and reports error two with the original frame.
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
open Tokenizer (Keeps)
open Spend.LegacyHashExample (invalidSingle invalidCoins invalidSingle_member invalidSingle_fields
  invalidSingle_fields32 invalidSingle_rejects)

/-- The independent rule and every linked run reject the same
parsed signature on the third input, with the original key commitment. -/
theorem invalidVerified (rep : Faithful encode sig) :
    let f := invalidSingle
    let _ := caller f.tx 2 f.coin
    Script.scriptCheck .none invalidCoins 2 f.tx = false ∧
      ∃ left right, Pair32 f.signature.data.dropLast left right ∧
        VerifiedThrough encode sig f.tx 2 f.input f.coin f.hash f.signature f.key 0x83
          left right false (RejectOutput f.hash f.signature.data f.key.data) := by
  intro fixture _
  obtain ⟨block, weight, member⟩ := invalidSingle_member
  obtain ⟨⟨key, _⟩, last, single, missing, _, _⟩ := invalidSingle_fields
  obtain ⟨l, r, pair, first, second, lo, hi⟩ := invalidSingle_fields32
  have spent : invalidCoins[2]? = some fixture.coin := rfl
  have run := reachVerifiedPair_of_weight rep weight member rfl fixture.selected spent
    fixture.seq fixture.pk fixture.size fixture.same fixture.good key last single missing
    pair first second lo hi
  rw [invalidSingle_rejects] at run
  exact ⟨invalidSingle_rejects, l, r, pair, run.reject fixture.seq fixture.size⟩

/-- For the explicit faithful layouts, one run takes all five calls,
writes the false result, releases the stack and returns zero with error two. -/
theorem invalidPublicReturn :
    let f := invalidSingle
    let _ := caller f.tx 2 f.coin
    ∃ l r ptr address array s z out start back final,
      VerifiedAt Core.SecpParse.pointBytes Core.SecpParse.pairBytes f.tx 2 f.coin f.hash
        f.signature.data f.key.data 0x83 l r false ptr address array s z ∧
      z.pc = coreRV64EvalScriptBase + 7352 ∧ z.regs 10 = 1 ∧
      readLE z.mem (Verify.child sp + 202) 1 = 0 ∧
      FalseOutput f.hash f.signature.data f.key.data ptr address array z out ∧
      CheckedTrace permissions out start ∧ start.pc = coreRV64VerifyScriptBase + 380 ∧
      Verify.StackDeleted permissions live respond coreRV64VerifyScriptBase
        sp array 4 [] start back ∧ Returns permissions back (· = final) ∧
      final.pc = 0x6200 ∧ GetOp.Restored regs final.regs ∧ final.regs 10 = 0 ∧
      (readLE final.mem 0x4000 4).truncate 32 = 2 ∧
      Keeps live (storeLE 4 out.mem 0x4000 2) final.mem := by
  intro fixture _
  obtain ⟨_, l, r, _, all⟩ := invalidVerified Core.SecpParse.faithful_example
  obtain ⟨ptr, address, array, s, z, trace, pc, success, bit, post⟩ := all.witness
  obtain ⟨out, start, back, final, tail⟩ := post.witness
  exact ⟨l, r, ptr, address, array, s, z, out, start, back, final, trace, pc, success, bit, tail⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
