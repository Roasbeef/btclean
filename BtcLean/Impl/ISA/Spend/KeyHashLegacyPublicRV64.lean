import BtcLean.Impl.ISA.Spend.KeyHashLegacyExecuteRV64
import BtcLean.Impl.ISA.Spend.KeyHashLegacyWitnessRV64

/-!
  # A concrete RV64 path through ECDSA to the public return

  Checked claims:
  * The same selected transaction supplies a reached missing-output SINGLE
    digest, an ECDSA call, a measured response and the final CHECKSIG item.
  * Choosing zeroed private scratch throughout yields a retiring public
    return with the same verdict and stack depth zero.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

/-- In this particular run each private scratch is zero. The original
signature, returned digest, actual ECDSA arguments and result bit feed
the same linked continuation down to Execute's return. -/
def RVExecutePath (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) (t : State) : Prop :=
  let sig := input.scriptSig.code.val
  let m := verifierMemory tx.body i input sig hash
  let scratch : Memory := fun _ => 0
  ∃ j r u v a b c g s y before start e f result,
    signature.data.getLast? = some method ∧
    LegacyHashAt m tx.body i hash signature.data method j r u ∧
    SigningCut u v 84 ∧ SingleRequest v a ∧ SingleGrant scratch a b ∧ SingleReturned u b c ∧
    ShaReply.argument c.mem (c.regs 10) (c.regs 11) =
      (Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).bytes ∧
    ProofAt j c g ∧ proofVerdict g = verdict ∧ ProofRequest signature key g ∧
    ProofGrant scratch g s ∧ ProofReturned s y ∧
    CheckSigCall m i sig hash signature key before start ∧ ProofHandler start y signature verdict ∧
    ProofSource signature verdict scratch start y e ∧
    ProofStep m i sig hash verdict start e f result ∧ ProofOutcome m verdict result t

/-- A successful key parse supplies an actual path through all earlier
services and the final return, so neither outcome is vacuous. -/
theorem RVLegacyExecute.witness {tx : Tx} {i : Nat} {input : TxIn} {hash : List UInt8}
    {signature key : Token} {method : UInt8} {verdict : Bool}
    (run : RVLegacyExecute tx i input hash signature key method verdict)
    (passed : keyParses key.data = true) :
    ∃ t, RVExecutePath tx i input hash signature key method verdict t ∧
      PushReturned live (verifierMemory tx.body i input input.scriptSig.code.val hash)
        old (window 0) 0x5000 0x6000 0 verdict t ∧ (verdict = true → t.mem acceptedPtr = 1) := by
  let scratch : Memory := fun _ => 0
  obtain ⟨j, _, _, _, _, build⟩ := RVLegacyThrough.witness run passed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, find⟩ := build scratch
  obtain ⟨_, _, _, _, _, _, r, _, actual, u, last, hashAt, eq, v, a, cut, ask, give⟩ :=
    find scratch
  subst actual
  obtain ⟨b, c, alloc, ret, digest, g, state, agrees, request, reply⟩ := give scratch
  obtain ⟨s, y, grant, back, _, before, start, call, handler, step⟩ := reply scratch
  obtain ⟨e, f, result, branch, placed, t, outcome, _⟩ := step scratch
  refine ⟨t, ⟨j, r, u, v, a, b, c, g, s, y, before, start, e, f, result, last, hashAt, cut, ask,
    alloc, ret, digest, state, agrees, request, grant, back, call, handler, branch, placed,
    outcome⟩, ?_⟩
  obtain ⟨_, _, _, _, done, held⟩ := outcome
  exact ⟨done, held⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
