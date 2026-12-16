import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubReturned

/-!
  # One reached RV64 CHECKSIG continuation

  Instantiate the comparison and each crypto reply on the same
  input. The last return hands its own saved Boolean to EvalScript.

  Checked claims:
  * The five crypto replies and both cleanup returns admit a run.
  * The continuation holds at the reached instruction with the helper success bit.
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

variable {next : Word → Word → Word → State → Prop}

/-- One checked hash, verification and cleanup run ends at CHECKSIG. -/
def VerifiedAt (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (coin : Coin) (hash signature key : List UInt8)
    (method : UInt8) (left right : List UInt8) (verdict : Bool)
    (ptr address array : Word) (s z : State) : Prop :=
  let _ := caller tx i coin
  ∃ t w x v p n o u,
    SingleAt tx i coin hash signature key method verdict ptr address array s t w x ∧
    VerifiedRun encode sig signature key left right x v p n o verdict ∧
    CheckerRelease signature.length w.regs o u ∧ HelperReturned verdict t u z ∧
    AtResult hash signature key ptr address array verdict z

/-- At least one admissible checked run reaches the helper's return
with success in x10, the actual verdict in memory and the stated continuation. -/
theorem VerifiedThrough.witness
    (run : VerifiedThrough encode sig tx i input coin hash sign pub method left right
      verdict next) :
    ∃ ptr address array s z,
      VerifiedAt encode sig tx i coin hash sign.data pub.data method left right verdict
        ptr address array s z ∧
      z.pc = coreRV64EvalScriptBase + 7352 ∧ z.regs 10 = 1 ∧
      readLE z.mem (Verify.child VerifyWitness.sp + 202) 1 = (if verdict then 1 else 0) ∧
      next ptr address array z := by
  let _ := caller tx i coin
  obtain ⟨ptr, address, array, s, t, w, x, v, p, route, checked, post⟩ :=
    CheckSigThrough.witness (supplied := caller tx i coin) run
  obtain ⟨n, o, actual⟩ := checked.witness
  obtain ⟨u, z, release, back, result, after⟩ := post n o actual
  exact ⟨ptr, address, array, s, z,
    ⟨t, w, x, v, p, n, o, u, route, actual, release, back, result⟩,
    result.pc, result.success, result.byte, after⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
