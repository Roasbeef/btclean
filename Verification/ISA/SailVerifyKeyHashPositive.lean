import SailVerifyKeyHashDecision

/-!
  # The paired RV64 transition from equality into CHECKSIG

  Checked claims:
  * Releasing the one-byte comparison result and reading the last
    token reach the checked handler with both original stack items.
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

variable [Core.CallerMemory (BitVec 64)]
variable {hash signature key : List UInt8} {ptr address array : Word}
  {s t v z : State}

/-- A successful comparison reaches the real CHECKSIG entry by
paired steps through the release and dispatch. The image bytes
remain available at the selected handler. -/
theorem positive (images : Loaded permissions Images s.mem)
    (test : Decided hash signature key ptr address array s t)
    (pass : EqualSuccess hash signature key ptr address array t v)
    (read : CheckedTrace permissions v z)
    (entered : Entered hash [(ptr, signature), (address, key)] array 4 4
      (0x10000 + 25) 172 2240 z) :
    PairedPath s z ∧ Loaded permissions Images z.mem := by
  obtain ⟨first, before⟩ := decision images test
  obtain ⟨u, release, next⟩ := pass.1
  have body := ((deleteAt release).trans (checked next)).trans (checked read)
  obtain ⟨after, steps⟩ := paired before body
  exact ⟨first.trans (steps (by rw [entered.1]; decide)), after⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.positive

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
