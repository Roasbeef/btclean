import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubRefusal
import BtcLean.Impl.ISA.RV64.VerifyKeyHashTrueReturn

/-!
  # A common RV64 public return for both signature outcomes

  The success branch leaves one payload for destruction. The
  failure branch leaves an empty vector. Both paths release the same
  four-slot array and agree on the return convention.

  Checked claims:
  * The public result distinguishes status zero from error two.
  * The checked return and its caller frame belong to the same verification run.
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

/-- Starting at the actual CHECKSIG helper return, the interpreter
and verifier release all live buffers and retire the final return.
The caller's status is zero on success and two on false. -/
def PairExit [supplied : Core.CallerMemory (BitVec 64)] (hash signature key : List UInt8)
    (ptr address array : Word) (verdict : Bool) (z final : State) : Prop :=
  (∃ out, (if verdict then TrueOutput hash signature key ptr address array z out
           else FalseOutput hash signature key ptr address array z out) ∧
    Verify.ThroughStack permissions live respond coreRV64VerifyScriptBase sp array 4
      (if verdict then [(payload 2, [1])] else []) out (· = final) ∧
    (if verdict then ∃ heap, Verify.Routed sp (templateLow sp) out.mem heap ∧
        Keeps live (storeLE 4 heap 0x4000 0) final.mem
     else Keeps live (storeLE 4 out.mem 0x4000 2) final.mem)) ∧
  final.pc = 0x6200 ∧ GetOp.Restored regs final.regs ∧
  final.regs 10 = (if verdict then 1 else 0) ∧
  (readLE final.mem 0x4000 4).truncate 32 = (if verdict then 0 else 2)

/-- The one-byte and empty branches return the same Boolean as the
byte left by the helper, with the corresponding public status. -/
theorem AtResult.publicExit [supplied : Core.CallerMemory (BitVec 64)]
    (result : AtResult hash signature key ptr address array verdict z)
    (size : hash.length = 20) (arr : array = headers 4)
    (space : Core.Heap.Fresh (retained ptr address array signature key)
      permissions.readable permissions.writable 0 0 (payload 2) 1) :
    ∃ final, PairExit hash signature key ptr address array verdict z final := by
  subst array
  cases verdict
  · obtain ⟨out, exit⟩ := result.reject size
    have rejected : RejectOutput hash signature key ptr address (headers 4) z :=
      ⟨out, exit, exit.finish size⟩
    obtain ⟨u, start, back, final, path, trace, dest, drops, ret, pc, frame, value, error, live⟩ :=
      rejected.witness
    exact ⟨final, ⟨u, path, ⟨start, back, trace, dest, drops, ret⟩, live⟩, pc, frame, value, error⟩
  obtain ⟨out, exit⟩ := result.accept size space
  obtain ⟨start, back, path, dest, drops, before, final, trace, dec, step, heap, route,
    pc, frame, value, status, kept⟩ := exit.finish size
  exact ⟨final, ⟨out, exit, ⟨start, back, path, dest, drops,
    ⟨before, final, trace, dec, step, rfl⟩⟩, heap, route, kept⟩, pc, frame, value,
    status (by decide)⟩

/-- All admitted replies to the five crypto requests reach the public
return for the same selected input and computed verdict. -/
def PublicSingle (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (sign pub : Script.Token) (method : UInt8) (left right : List UInt8) (verdict : Bool) : Prop :=
  let _ := caller tx i coin
  VerifiedThrough encode sig tx i input coin hash sign pub method left right verdict
    fun ptr address array z =>
      ∃ final, PairExit hash sign.data pub.data ptr address array verdict z final

/-- The actual signature verdict determines both public exit branches
after the helper returns to the locking interpreter. -/
theorem VerifiedSingle.toPublic
    (run : VerifiedSingle encode sig tx i input coin hash sign pub method left right verdict)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (size : hash.length = 20) :
    PublicSingle encode sig tx i input coin hash sign pub method left right verdict := by
  apply run.finish seq size
  intro _ ptr address array z arr space result
  exact result.publicExit size arr space

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
