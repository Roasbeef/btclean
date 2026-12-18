import SailVerifyKeyHashPublicCases

/-!
  # Opposite public returns under a concrete faithful layout

  Checked claims:
  * Two paired runs reach the supplied public ABI at 0x6200,
    one with result one and status zero and the other with result
    zero and status two.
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

open Core.SecpParse (Pair32 pointBytes pairBytes faithful_example)
open Spend.LegacyHashExample

/-- A paired call under the explicit representation restores its
caller at the original return PC with the given result and status. -/
def CallerResult (f : Fixture) (ok : Bool) (value : Word) (status : BitVec 32) : Prop :=
  ∃ left right final, Pair32 f.signature.data.dropLast left right ∧
    PublicRun pointBytes pairBytes f.tx 2 f.input f.coin f.hash f.signature f.key 0x83
      left right ok final ∧
    final.pc = 0x6200 ∧ GetOp.Restored regs final.regs ∧ final.regs 10 = value ∧
    (readLE final.mem 0x4000 4).truncate 32 = status

/-- The concrete representation realizes the entire paired
public execution with its measured Boolean and status word. -/
theorem PublicCase.caller {f : Fixture} {coins : List Coin} {ok : Bool}
    (run : PublicCase f coins ok) :
    CallerResult f ok (if ok then 1 else 0) (if ok then 0 else 2) := by
  obtain ⟨_, left, right, pair, proof⟩ := run
  obtain ⟨final, path, result⟩ := (proof _ _ faithful_example).witness
  exact ⟨left, right, final, pair, path, result⟩

/-- The signed third input reaches public success. Changing the
signature scalars reaches a false verdict with error two. -/
theorem publicReturns :
    CallerResult signedSingle true 1 0 ∧ CallerResult invalidSingle false 0 2 :=
  ⟨publicCases.1.caller, publicCases.2.caller⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.PublicCase.caller
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.publicReturns

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
