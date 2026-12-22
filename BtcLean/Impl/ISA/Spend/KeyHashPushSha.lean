import BtcLean.Impl.ISA.Spend.KeyHashConstructorSha
import BtcLean.Impl.ISA.Spend.KeyHashPushes
import BtcLean.Impl.ISA.RV64.EngineWitnessPushDup
import BtcLean.Impl.ISA.X86.EngineWitnessPushDup
import BtcLean.Impl.ISA.RV64.EngineWitnessPushSha
import BtcLean.Impl.ISA.X86.EngineWitnessPushSha
import BtcLean.Impl.ISA.X86.EngineWitnessPushDigest
import BtcLean.Impl.ISA.X86.EngineWitnessPushDispatch

/-!
  # Both machines hash the selected key

  Checked claims:
  * Both btcd constructors reach the checked hash call on the same original key even with
    an empty signature.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open RV64.EngineWitness (window)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {mr mx : Memory} {flags : Flags} {body : TxBody} {i : Nat} {input : TxIn}
  {sig hash : List UInt8} {signature key : Token} {rv : Btcd.RiscV.State} {x : X86.State}

/-- Both btcd constructors reach the checked hash call on
the same original key even with an empty signature. -/
theorem Returned.shaForPushes
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : KeyHashPushes sig [signature, key]) (size : hash.length = 20) :
    ∃ r g, ShaReached mr mx flags body i sig hash signature key rv x r g := by
  obtain ⟨ri, xi⟩ := run.digestImages
  obtain ⟨_, rd⟩ := run.rvPath.duplicateForPushes ri seq size
  obtain ⟨_, xd⟩ := run.xPath.duplicateForPushes xi seq size
  obtain ⟨_, rc⟩ := rd.dispatch run.rvPath ri size
  obtain ⟨_, xc⟩ := xd.dispatchForPushes run.xPath xi seq size
  obtain ⟨_, _, rh⟩ := rc.digest ri
  obtain ⟨_, _, xh⟩ := xc.digestForPushes xi seq
  obtain ⟨r, rs⟩ := rh.shaForPushes ri seq
  obtain ⟨g, xs⟩ := xh.shaForPushes xi seq
  have rf := run.rvPath.view.after rs.fixed
  have xf := run.xPath.view.after xs.fixed
  refine ⟨r, g, rs, xs, ⟨rs.length.trans xs.length.symm, ?_⟩, rf, xf,
    run.rvCaller.embedded rf (RV64.EngineWitness.KeyHash.transactionKept rs.data.kept),
    run.xCaller.embedded xf (X86.EngineWitness.KeyHash.transactionKept xs.data.kept)⟩
  intro j hj
  rw [rs.length] at hj
  exact (rs.input j hj).trans (xs.input j hj).symm

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
