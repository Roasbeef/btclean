import BtcLean.Impl.ISA.Spend.KeyHashConstructorDigest
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagReject
import BtcLean.Impl.ISA.X86.EngineWitnessFlagReject

/-!
  # Both flagged btcd executions reject a key hash mismatch

  The two HASH160 handlers have returned to Step. Resume each engine
  with the same scripts and flags. The on-chain commitment and the
  digest of the second push determine the equality branch.

  Checked claims:
  * Both callers receive error 21 on a mismatch after OP_0.
  * Every pair of scratch choices for each error path reaches the
    real Execute callers with error 21 and the same false verdict.
  * Both engines retain their flags, input index and stripped body.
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

/-- Both returned engines reach the public Execute callers with the
same verdict, the error object and the original transaction fields. -/
structure Rejected (mr mx : Memory) (flags : Flags) (body : TxBody) (i : Nat)
    (sig hash : List UInt8) (signature key : Token)
    (rv : Btcd.RiscV.State) (x : X86.State) (z : Btcd.RiscV.State) (w : X86.State)
    (rl rr xl xr : Memory) (rf : Btcd.RiscV.State) (xf : X86.State) (ok : Bool) : Prop where
  /-- The measured RV64 comparison and all subsequent returns use one execution. -/
  rvPath : RV64.EngineWitness.WithWitness.Mismatch mr flags i sig hash signature key rv z rl rr rf
  /-- The measured x86-64 comparison and all subsequent returns use one execution. -/
  xPath : X86.EngineWitness.WithWitness.Mismatch mx sig hash signature key x w xl xr xf
  /-- Both targets returned to the supplied caller with the linked error type. -/
  returned : rf.pc = 0x5000 ∧ xf.pc = 0x5000 ∧
    rf.regs 10 = btcdRV64ErrorITabBase ∧ xf.regs 0 = btcdAMD64ErrorITabBase
  /-- Each ABI error pointer addresses the complete EQUALVERIFY error. -/
  errors : ErrorAt rf.mem (rf.regs 11) 21 (window 6) 21 ∧
    ErrorAt xf.mem (xf.regs 3) 21 (window 6) 21
  /-- The two actual Go error interfaces report the given verdict. -/
  verdict : (rf.regs 10 == 0) = ok ∧ (xf.regs 0 == 0) = ok
  /-- Both engines retain the constructor arguments and the same stripped body. -/
  fields : ConstructorView mr rf.mem flags i ∧ ConstructorView mx xf.mem flags i ∧
    TxFixture.BodyAt rf.mem (window 0 + 8) i body ∧ TxFixture.BodyAt xf.mem (window 0 + 8) i body

/-- A mismatch returns the linked error on both targets for
either unlocking form and every error service scratch. -/
theorem DigestReached.rejectInitial
    (calls : DigestReached mr mx flags body i sig hash signature key rv x r g
      r₁ r₂ r₃ x₁ x₂ x₃ z w)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : InitialPushSequence sig [signature, key]) (size : hash.length = 20)
    (different : Hash160.hash160 key.data ≠ hash) :
    ∀ rl rr xl xr, ∃ rf xf,
      Rejected mr mx flags body i sig hash signature key rv x z w rl rr xl xr rf xf false := by
  obtain ⟨ri, xi⟩ := run.digestImages
  obtain ⟨_, push⟩ := calls.rvHash.push run.rvPath ri size
  obtain ⟨_, _, _, _, rc⟩ := push.compare run.rvPath ri size
  obtain ⟨_, _, _, _, _, xc⟩ := calls.xHash.compareInitial run.xPath xi seq size
  intro rl rr xl xr
  obtain ⟨rf, rp⟩ := rc.reject ri different rl rr
  obtain ⟨xf, xp⟩ := xc.rejectInitial xi seq different xl xr
  have rvFields := run.rvPath.view.after rp.fixed
  have xFields := run.xPath.view.after xp.fixed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rpc, _, _, rt, _, _, _, re, _⟩ := rp.path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, xpc, _, _, _, _, _, _, xt, _, _, _, xe, _⟩ := xp.path
  exact ⟨rf, xf, rp, xp, ⟨rpc, xpc, rt, xt⟩, ⟨re, xe⟩, ⟨rp.verdict, xp.verdict⟩,
    rvFields, xFields,
    run.rvCaller.embedded rvFields (RV64.EngineWitness.KeyHash.transactionKept rp.kept),
    run.xCaller.embedded xFields (X86.EngineWitness.KeyHash.transactionKept xp.kept)⟩

/-- Starting at the two linked digest returns, a mismatch reaches
error 21 on both targets for all four error service scratch choices. -/
theorem DigestReached.reject
    (calls : DigestReached mr mx flags body i sig hash signature key rv x r g
      r₁ r₂ r₃ x₁ x₂ x₃ z w)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : PushSequence sig [signature, key]) (size : hash.length = 20)
    (different : Hash160.hash160 key.data ≠ hash) :
    ∀ rl rr xl xr, ∃ rf xf,
      Rejected mr mx flags body i sig hash signature key rv x z w rl rr xl xr rf xf false := by
  exact DigestReached.rejectInitial calls run (.inl seq) size different

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
