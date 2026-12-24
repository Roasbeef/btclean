import BtcLean.Impl.ISA.Spend.KeyHashZeroKeyConstructors
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyExecuted

/-!
  # The selected btcd x86-64 caller with an empty public key

  The constructor's loader supplies the original transaction index,
  both scripts and the complete verifier and digest images. The x86-64
  execution starts from that caller's returned engine.

  Checked claims:
  * The selected x86-64 engine executes the two pushes and returns the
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

/-- The selected constructor's x86-64 engine reaches the verified
Execute error return for every represented empty-key input. -/
theorem Returned.executeZeroKeyX86
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : ZeroKeyPush sig signature op) (size : hash.length = 20)
    (first second third left right scratch allocation assignment : Memory) :
    ∃ out, X86.EngineWitness.WithWitness.ZeroKeyExecuted mx flags i sig hash signature op x
      first second third left right scratch allocation assignment out false := by
  have caller := run.xCaller.loader
  have fit := caller.bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have images := (X86.EngineWitness.WithWitness.installed caller.valid fit caller.sigSmall
    caller.pkSmall run.xCaller.installed).1
  exact run.xPath.executeZeroKey seq images run.digestImages.2 size
    first second third left right scratch allocation assignment

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
