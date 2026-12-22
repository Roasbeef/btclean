import BtcLean.Impl.ISA.Spend.KeyHashConstructorReject
import BtcLean.Impl.ISA.Spend.KeyHashPushes
import BtcLean.Impl.ISA.X86.EngineWitnessPushReject
import BtcLean.Impl.ISA.X86.EngineWitnessPushEqual

/-!
  # Both EQUALVERIFY calls reject a mismatch

  Checked claims:
  * A mismatch returns the linked error on both targets for the unlocking script and every
    error service scratch.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory)
open RV64.EngineWitness (window)
open TokenizerImages

set_option maxRecDepth 65536

variable {mr mx : Memory} {flags : Flags} {body : TxBody} {i : Nat} {input : TxIn}
  {sig hash : List UInt8} {signature key : Token} {rv r z : Btcd.RiscV.State} {x g w : X86.State}
  {r₁ r₂ r₃ x₁ x₂ x₃ : Memory}

/-- A mismatch returns the linked error on both targets for
a pair of pushes and every error service scratch. -/
theorem DigestReached.rejectForPushes
    (calls : DigestReached mr mx flags body i sig hash signature key rv x r g
      r₁ r₂ r₃ x₁ x₂ x₃ z w)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : KeyHashPushes sig [signature, key]) (size : hash.length = 20)
    (different : Hash160.hash160 key.data ≠ hash) :
    ∀ rl rr xl xr, ∃ rf xf,
      Rejected mr mx flags body i sig hash signature key rv x z w rl rr xl xr rf xf false := by
  obtain ⟨ri, xi⟩ := run.digestImages
  obtain ⟨_, push⟩ := calls.rvHash.push run.rvPath ri size
  obtain ⟨_, _, _, _, rc⟩ := push.compare run.rvPath ri size
  obtain ⟨_, _, _, _, _, xc⟩ := calls.xHash.compareForPushes run.xPath xi seq size
  intro rl rr xl xr
  obtain ⟨rf, rp⟩ := rc.reject ri different rl rr
  obtain ⟨xf, xp⟩ := xc.rejectForPushes xi seq different xl xr
  have rvFields := run.rvPath.view.after rp.fixed
  have xFields := run.xPath.view.after xp.fixed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rpc, _, _, rt, _, _, _, re, _⟩ := rp.path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, xpc, _, _, _, _, _, _, xt, _, _, _, xe, _⟩ := xp.path
  exact ⟨rf, xf, rp, xp, ⟨rpc, xpc, rt, xt⟩, ⟨re, xe⟩, ⟨rp.verdict, xp.verdict⟩,
    rvFields, xFields,
    run.rvCaller.embedded rvFields (RV64.EngineWitness.KeyHash.transactionKept rp.kept),
    run.xCaller.embedded xFields (X86.EngineWitness.KeyHash.transactionKept xp.kept)⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
