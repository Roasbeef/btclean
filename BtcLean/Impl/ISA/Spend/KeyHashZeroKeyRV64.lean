import BtcLean.Impl.ISA.Spend.KeyHashZeroKeyConstructors
import BtcLean.Impl.ISA.RV64.EngineWitnessZeroKeyExecuted

/-!
  # The selected btcd RV64 caller with an empty public key

  The constructor's loader supplies the original transaction index,
  both scripts and the complete verifier and digest images. The RV64
  execution starts from that caller's returned engine.

  Checked claims:
  * The selected RV64 engine executes the two pushes and returns the
    matching script error and a false verdict for every scratch choice.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory)

set_option autoImplicit false
set_option maxRecDepth 65536

variable {mr mx : Memory} {flags : Flags} {body : TxBody} {i : Nat} {input : TxIn}
  {sig hash : List UInt8} {signature : Token} {op : UInt8}
  {rv : Btcd.RiscV.State} {x : X86.State}

/-- The selected constructor's RV64 engine reaches the verified
Execute error return for every represented empty-key input. -/
theorem Returned.executeZeroKeyRV64
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : ZeroKeyPush sig signature op) (size : hash.length = 20)
    (first second third left right scratch allocation assignment : Memory) :
    ∃ out, RV64.EngineWitness.WithWitness.ZeroKeyExecuted mr flags i sig hash signature op rv
      first second third left right scratch allocation assignment out false := by
  have caller := run.rvCaller.loader
  have fit := caller.bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have images := (RV64.EngineWitness.WithWitness.installed caller.valid fit caller.sigSmall
    caller.pkSmall run.rvCaller.installed).1
  exact run.rvPath.executeZeroKey seq images run.digestImages.1 size
    first second third left right scratch allocation assignment

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
