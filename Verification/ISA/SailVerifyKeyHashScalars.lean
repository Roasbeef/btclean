import SailVerifyKeyHashParserFrame

/-!
  # The two RV64 copies into a compact ECDSA argument

  Checked claims:
  * Each measured scalar comes from the appropriate field
    and the original responder moves exactly its 32 bytes.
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

open BtcLean.Secp256k1

variable {s t u v w a b c d e f g j k l n o out : State}
  {left right signature key : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64} {ok : Bool}

/-- The checked stub supplies the original length and actual link
for each of the two disjoint 32-byte transfers. -/
theorem scalarCopy {second : Bool} (step : ScalarMoved second s t) : SigPath s t := by
  obtain ⟨call, path, pc, args, _, reply⟩ := step.path
  obtain ⟨_, read, write, gap⟩ := step.safe
  exact (SigPath.checked path).tail (.inr (serviceCopy pc reply (args.reply pc)
    args.2.2.2.1 args.2.2.1 args.2.2.2.2 (by decide) read write gap))

/-- The field tests and both actual copies lead to the measured
compact parser call with all images still available. -/
theorem scalars (images : Loaded permissions Images c.mem)
    (first : AfterLeft left right a c d) (second : AfterRight left right a d e)
    (filled : AtPair left right a e f) :
    PairedSig c f ∧ Loaded permissions Images f.mem := by
  obtain ⟨_, readL, putL⟩ := first.path
  obtain ⟨_, readR, putR⟩ := second.path
  have lcopy := (SigPath.checked readL).trans (scalarCopy putL)
  have rcopy := (SigPath.checked readR).trans (scalarCopy putR)
  obtain ⟨kept, paired⟩ := SigPath.paired images
    ((lcopy.trans rcopy).trans (SigPath.checked filled.path))
  exact ⟨paired (by rw [filled.request.pc]; decide), kept⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.scalarCopy
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.scalars

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
