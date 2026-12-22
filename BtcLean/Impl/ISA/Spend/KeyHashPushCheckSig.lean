import BtcLean.Impl.ISA.Spend.KeyHashConstructorCheckSig
import BtcLean.Impl.ISA.Spend.KeyHashPushes
import BtcLean.Impl.ISA.X86.EngineWitnessPushCheckSig
import BtcLean.Impl.ISA.X86.EngineWitnessPushEqual

/-!
  # The comparison reaches both CHECKSIG entries

  Checked claims:
  * A matching commitment reaches the two measured CHECKSIG entries with the actual first
    item and key.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open RV64.EngineWitness (window)
open SpendImages

set_option maxRecDepth 65536

variable {mr mx : Memory} {flags : Flags} {body : TxBody} {i : Nat} {input : TxIn}
  {sig hash : List UInt8} {signature key : Token} {rv r z : Btcd.RiscV.State} {x g w : X86.State}
  {r₁ r₂ r₃ x₁ x₂ x₃ : Memory}

/-- A matching commitment reaches the two measured CHECKSIG
entries with the actual first item and key. -/
theorem DigestReached.checkSigForPushes
    (calls : DigestReached mr mx flags body i sig hash signature key rv x r g
      r₁ r₂ r₃ x₁ x₂ x₃ z w)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : KeyHashPushes sig [signature, key]) (size : hash.length = 20)
    (same : Hash160.hash160 key.data = hash) :
    ∀ rl rr xl xr, ∃ rf xf,
      CheckReached mr mx flags body i sig hash signature key rv x z w rl rr xl xr rf xf := by
  obtain ⟨ri, xi⟩ := run.digestImages
  obtain ⟨_, push⟩ := calls.rvHash.push run.rvPath ri size
  obtain ⟨_, _, _, _, rc⟩ := push.compare run.rvPath ri size
  obtain ⟨_, _, _, _, _, xc⟩ := calls.xHash.compareForPushes run.xPath xi seq size
  intro rl rr xl xr
  obtain ⟨rf, rp⟩ := rc.checkSig ri size same rl rr
  obtain ⟨xf, xp⟩ := xc.checkSigForPushes calls.xHash run.xPath xi seq size same xl xr
  have rvFields := run.rvPath.view.after rp.fixed
  have xFields := run.xPath.view.after xp.fixed
  exact ⟨rf, xf, rp, xp, ⟨rp.entry.1, xp.entry.1⟩, ⟨rp.entry.2.2, xp.entry.2.2⟩,
    rvFields, xFields,
    run.rvCaller.embedded rvFields (RV64.EngineWitness.KeyHash.transactionKept rp.kept),
    run.xCaller.embedded xFields (X86.EngineWitness.KeyHash.transactionKept xp.kept)⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
