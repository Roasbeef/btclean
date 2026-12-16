import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubReached
import BtcLean.Impl.ISA.RV64.VerifyKeyHashFalseReturn

/-!
  # A false ECDSA bit reaches RV64 VerifyScript

  A signature can fail after both parses. CHECKSIG itself then
  succeeds with an empty result vector. The final stack check turns
  that vector into the public rejection.

  Checked claims:
  * The original checker reaches the public failure after each admitted false reply.
  * That execution publishes error two and restores the caller's nonvolatile registers.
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
/-- The interpreter pushes the empty vector and returns to the public
verifier. The verifier reports false, releases the array and returns zero. -/
def RejectOutput [supplied : Core.CallerMemory (BitVec 64)]
    (hash signature key : List UInt8) (ptr address array : Word) (z : State) : Prop :=
  ∃ out, FalseOutput hash signature key ptr address array z out ∧
    Verify.ThroughStack permissions live respond coreRV64VerifyScriptBase sp array 4 [] out
      (fun final => final.pc = regs 1 ∧ GetOp.Restored regs final.regs ∧
        final.regs 10 = 0 ∧ (readLE final.mem 0x4000 4).truncate 32 = 2 ∧
        Keeps live (storeLE 4 out.mem 0x4000 2) final.mem)

/-- Any verified false bit goes through the helper return, both
operand releases, the empty stack item and the public rejection. -/
theorem VerifiedSingle.reject
    (run : VerifiedSingle encode sig tx i input coin hash sign pub method left right false)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (size : hash.length = 20) :
    let _ := caller tx i coin
    VerifiedThrough encode sig tx i input coin hash sign pub method left right false
      (RejectOutput hash sign.data pub.data) := by
  let _ := caller tx i coin
  apply run.finish seq size
  intro _ ptr address array z arr _ result
  subst array
  obtain ⟨out, exit⟩ := result.reject size
  exact ⟨out, exit, exit.finish size⟩

/-- At least one checked path from the resumed interpreter retires
the public return with zero in x10 and two in the caller's error slot. -/
theorem RejectOutput.witness [supplied : Core.CallerMemory (BitVec 64)]
    (reject : RejectOutput hash signature key ptr address array z) :
    ∃ out start back final, FalseOutput hash signature key ptr address array z out ∧
      CheckedTrace permissions out start ∧ start.pc = coreRV64VerifyScriptBase + 380 ∧
      Verify.StackDeleted permissions live respond coreRV64VerifyScriptBase
        sp array 4 [] start back ∧ Returns permissions back (· = final) ∧
      final.pc = 0x6200 ∧ GetOp.Restored regs final.regs ∧ final.regs 10 = 0 ∧
      (readLE final.mem 0x4000 4).truncate 32 = 2 ∧
      Keeps live (storeLE 4 out.mem 0x4000 2) final.mem := by
  obtain ⟨out, exit, start, back, path, entry, deleted, before, final,
    trace, dec, last, pc, restored, result, status, kept⟩ := reject
  exact ⟨out, start, back, final, exit, path, entry, deleted,
    ⟨before, final, trace, dec, last, rfl⟩, pc, restored, result, status, kept⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
