import SailVerifyKeyHashCopy

/-!
  # The RV64 checker reaches the linked SignatureHash call

  Checked claims:
  * The original stack pair leads through both transfers and
    the measured method load into the same hash routine in Sail.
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
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {s t v z : State} {P Q : Word → Word → Word → State → Prop}

variable {a b c w : State} {method : UInt8}

/-- The original key and script reach the checker and its
shortened signature supplies the actual signing method. -/
def HashSite (hash signature key : List UInt8) (method : UInt8)
    (ptr address array : Word) (s t w a b c : State) : Prop :=
  CheckerCall hash signature key ptr address array s t w ∧
    CheckerAllocated hash signature key ptr address array t.regs w a ∧
    CheckerTransferred hash signature key ptr address array t.regs w.regs a b ∧
    AtSignatureHash hash signature key ptr address array t.regs w.regs method b c ∧
    PairedSig w c ∧ Loaded permissions Images c.mem

/-- The checked argument setup and linked call follow the same
reached checker, allocation and transfer in the paired path. -/
theorem hashSite (images : Loaded permissions Images s.mem)
    (checker : AtChecker hash signature key ptr address array s t w)
    (allocation : CheckerAllocated hash signature key ptr address array t.regs w a)
    (copied : CheckerTransferred hash signature key ptr address array t.regs w.regs a b)
    (call : AtSignatureHash hash signature key ptr address array t.regs w.regs method b c) :
    HashSite hash signature key method ptr address array s t w a b c := by
  have entered := checkerCall images checker
  have path := ((allocateSignature allocation).trans (copiedSignature copied)).trans
    (SigPath.checked call.path)
  obtain ⟨kept, ran⟩ := SigPath.paired entered.2.2.2 path
  exact ⟨entered, allocation, copied, call, ran (by rw [call.pc]; decide), kept⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.hashSite

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
