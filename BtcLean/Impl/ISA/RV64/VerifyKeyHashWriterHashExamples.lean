import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterHashReach
import BtcLean.Impl.ISA.Spend.LegacyHashAllVerdict

/-!
  # Two ordinary RV64 Core returns with the same signing hash

  The positive and negative calls have different signatures.
  Both return the digest of the same 172-byte message at the
  actual ABI pointer. Verification of the signature follows.

  Checked claims:
  * A concrete checked return exposes every independent digest byte.
  * Both examples recover the same 32-byte digest and restore their callers.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {signature key : Script.Token}
  {coins : List Coin} {b : BtcLean.Block} {hash : List UInt8} {method : UInt8}
  {P Q : State → State → Prop}
  {verdict : Bool}

open Core.Legacy (inputCount inputPrefix)
open BtcLean.Serialize
variable {size : hash.length = 20}


/-- The actual linked method-one hash return restores the caller
and points to all 32 bytes of the independently defined digest. -/
theorem existsHash_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some 1) :
    ∃ entry out : State, SelectedHash tx i coin hash signature.data 1 entry ∧
      localTest entry = Script.scriptCheck .none coins i tx ∧
      out.pc = coreRV64CheckECDSASignatureBase + 316 ∧ GetOp.Restored entry.regs out.regs ∧
      out.regs 10 = hashResult ∧ ResultWrites entry.mem out.mem ∧
      ShaReply.argument out.mem (out.regs 10) 32 =
        (Script.Sighash.legacy (Spend.keyHashCode hash signature.data) tx i 1).bytes := by
  obtain ⟨entry, out, origin, test, post, _⟩ :=
    (reachHash_of_weight weight member ordered selected spent seq pk size same shape last).witness
  exact ⟨entry, out, origin, test, post.pc, post.restored, post.result, post.frame, post.digest⟩

open Spend.LegacyHashExample

/-- A return to the checker exposes the common digest through x10
while retaining the actual input and original checker test. -/
def ExampleHashReturn (f : Fixture) (verdict : Bool) : Prop :=
  ∃ entry out : State, SelectedHash f.tx 2 f.coin f.hash f.signature.data 1 entry ∧
    localTest entry = verdict ∧ out.pc = coreRV64CheckECDSASignatureBase + 316 ∧
    GetOp.Restored entry.regs out.regs ∧ out.regs 10 = hashResult ∧
    ResultWrites entry.mem out.mem ∧ ShaReply.argument out.mem (out.regs 10) 32 = allDigest

private theorem hashOf {f : Fixture} {verdict : Bool} (fields : AllFields f)
    (test : Script.scriptCheck .none allCoins 2 f.tx = verdict) :
    ExampleHashReturn f verdict := by
  obtain ⟨⟨b, weight, member⟩, ordered, spent, _, _, _, last, _, digest⟩ := fields
  obtain ⟨entry, out, origin, localCheck, pc, restored, ptr, frame, result⟩ :=
    existsHash_of_weight weight member ordered f.selected spent f.seq f.pk f.size f.same
      f.good last
  exact ⟨entry, out, origin, localCheck.trans test, pc, restored, ptr, frame, result.trans digest⟩

/-- Both ordinary examples return the same digest at the checked
pointer, with opposite independent verdicts on the original inputs. -/
theorem hashExamples : ExampleHashReturn signedAll true ∧ ExampleHashReturn invalidAll false :=
  ⟨hashOf signedAll_fields signedAll_accepts, hashOf invalidAll_fields invalidAll_rejects⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
