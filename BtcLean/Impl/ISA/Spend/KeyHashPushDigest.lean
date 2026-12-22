import BtcLean.Impl.ISA.Spend.KeyHashConstructorDigest
import BtcLean.Impl.ISA.Spend.KeyHashPushes
import BtcLean.Impl.ISA.X86.EngineWitnessPushHashBack

/-!
  # Both handlers receive the same digest

  Checked claims:
  * Both targets receive the same digest after hashing the original second item for
    arbitrary hash service scratch.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (Memory)
open RV64.EngineWitness (window)
open SpendImages Tokenizer

set_option maxRecDepth 65536

variable {mr mx : Memory} {flags : Flags} {body : TxBody} {i : Nat} {input : TxIn}
  {sig hash : List UInt8} {signature key : Token} {rv r : Btcd.RiscV.State} {x g : X86.State}

/-- Both targets receive the same digest after hashing the
original second item for arbitrary hash service scratch. -/
theorem ShaReached.digestForPushes
    (calls : ShaReached mr mx flags body i sig hash signature key rv x r g)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : KeyHashPushes sig [signature, key]) (r₁ r₂ r₃ x₁ x₂ x₃ : Memory) :
    ∃ z w, DigestReached mr mx flags body i sig hash signature key rv x r g
      r₁ r₂ r₃ x₁ x₂ x₃ z w := by
  obtain ⟨ri, xi⟩ := run.digestImages
  obtain ⟨z, hr⟩ := calls.rvSha.finishHash ri r₁ r₂ r₃
  obtain ⟨w, hx⟩ := calls.xSha.finishHashForPushes xi seq x₁ x₂ x₃
  have rf := run.rvPath.view.after hr.fixed
  have xf := run.xPath.view.after hx.fixed
  refine ⟨z, w, hr, hx, ?_, ?_, rf, xf,
    run.rvCaller.embedded rf (RV64.EngineWitness.KeyHash.transactionKept hr.stack.kept),
    run.xCaller.embedded xf (X86.EngineWitness.KeyHash.transactionKept hx.stack.kept)⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rr⟩ := hr.path
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, xr⟩ := hx.path
    obtain ⟨_, pc, _, _, nil, val, _⟩ := rr
    exact ⟨pc, nil, val, xr.pc, xr.nil⟩
  intro j hj
  have bound : j < (Hash160.hash160 key.data).length := by rw [Hash160.hash160_length]; exact hj
  exact (hr.stack.digest j bound).trans (hx.stack.digest j bound).symm

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
