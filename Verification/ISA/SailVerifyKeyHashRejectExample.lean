import SailVerifyKeyHashReject
import BtcLean.Impl.ISA.Spend.KeyHashBoundary

/-!
  # Paired RV64 mismatches at both payload sizes

  Each example changes the first commitment byte. The first uses
  a direct push and PUSHDATA1. The second has two 520-byte bodies.

  Checked claims:
  * Both cases admit paired public returns at the original PC
    with the caller restored, zero in x10 and error eleven.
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

open Spend.KeyHashBoundary (changeFirst changeFirst_ne mixed_rejections maximum_rejections)

/-- The changed commitment rejects every response and a particular
paired path witnesses the actual public result. -/
def MismatchResult (sig signature key : List UInt8) : Prop :=
  let hash := changeFirst (Hash160.hash160 key)
  Rejected sig hash signature key ∧
    ∃ ptr address array fresh x digest s out,
      Observed sig hash signature key ptr address array fresh x digest s ∧
      RejectedAt hash signature key ptr address array s out ∧
      out.pc = 0x6200 ∧ GetOp.Restored regs out.regs ∧ out.regs 10 = 0 ∧
      (readLE out.mem 0x4000 4).truncate 32 = 11

/-- A first-byte mismatch in an actual checked rejection admits
the paired path and the corresponding measured caller result. -/
theorem changed {sig signature key : List UInt8}
    (run : Rejects sig (changeFirst (Hash160.hash160 key)) signature key false) :
    MismatchResult sig signature key := by
  have all := liftReject (changeFirst_ne (Hash160.hash160_length key)).1 run
  obtain ⟨ptr, address, array, fresh, x, digest, s, out, observed, exit, _, returned⟩ :=
    all.witness
  exact ⟨all, ptr, address, array, fresh, x, digest, s, out, observed, exit, returned⟩

/-- The mixed one-byte pushes reject after the commitment changes. -/
theorem mixed : MismatchResult Spend.PushExample.bytes [0] [1] :=
  changed mixed_rejections.2.2.1

/-- Two full-size pushes reject after the same commitment change. -/
theorem maximum :
    let a := List.replicate 520 (76 : UInt8)
    let b := List.replicate 520 (255 : UInt8)
    MismatchResult (([78, 8, 2, 0, 0] ++ a) ++ ([78, 8, 2, 0, 0] ++ b)) a b :=
  changed maximum_rejections.2.2.1

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.changed
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.mixed
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.maximum

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
