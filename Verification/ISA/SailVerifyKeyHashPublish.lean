import SailVerifyKeyHashVerified
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubExit

/-!
  # Two linked returns from verifier to EvalScript

  Checked claims:
  * The original sized delete, checker return and helper
    return preserve the operand addresses and publish the tested byte.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

set_option maxRecDepth 65536

open Core.Legacy (caller)
open Core.SecpParse (Pair32 Faithful)
open BtcLean.Secp256k1

variable {hash signature key left right : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64} {ok : Bool}
  {ptr address array : Word} {s t u v w x p n o z : State}
  {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {sign pub : Script.Token}
  {coins : List Coin} {block : BtcLean.Block} {method : UInt8}
  {next : Word → Word → Word → State → Prop}

/-- The signature buffer is released through the exact measured
request before the checker and helper retire their two returns. -/
theorem publish (images : Loaded permissions Images o.mem)
    (release : CheckerRelease signature.length w.regs o u)
    (back : HelperReturned ok t u z) :
    SigReturn o u ∧ SigReturn u z ∧ Loaded permissions Images z.mem := by
  obtain ⟨call, reply, path, site, _, _, _, _, _, _, _, _, _, _, _, _, service, _, _, ret, _⟩ :=
    release
  have ran : Across o reply := (checked path).tail (.inr ⟨service, .inr (.inl site)⟩)
  obtain ⟨first, here⟩ := ending images (SigPath.across ran) ret
  exact ⟨first, ending here .refl back.path⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked returns on a verified path publish the verdict
in the interpreter frame while the helper returns success. -/
def Published (hash signature key : List UInt8) (ok : Bool) (ptr address array : Word)
    (t w o u z : State) : Prop :=
  CheckerRelease signature.length w.regs o u ∧ HelperReturned ok t u z ∧
    AtResult hash signature key ptr address array ok z ∧
    SigReturn o u ∧ SigReturn u z ∧ Loaded permissions Images z.mem

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.publish

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
