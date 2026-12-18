import SailVerifyKeyHashScan

/-!
  # The paired RV64 virtual signature-checking call

  Checked claims:
  * Both encoding tests and the script-code scan precede the
    actual call to the checker on the two original stack vectors.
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

variable {u w : State} {r : Nat → Word}

/-- The signature helper reaches the first encoding test by
constructing and deleting the actual canonical push and releasing
its backing allocation only on the external storage path. -/
theorem encodingSite (run : AtEncoding hash signature key ptr address array s t u) :
    AtSigCall hash signature key ptr address array s t ∧ SigPath t u := by
  obtain ⟨_, _, _, _, _, build, start, scan, cleanup⟩ := run.path
  exact ⟨build.call, (((builder build).trans (SigPath.checked start.trace)).trans
    (deleted scan)).trans (cleaned cleanup)⟩

/-- Both clear-flags tests execute their checked calls and
actual returns before the dispatch through the checker table. -/
theorem encodings (run : Encoded hash signature key ptr address array r u v) : SigPath u v := by
  obtain ⟨a, back, b, first, _, _, _, _, _, ret, _, _, second, _, _, _, _, _, _, exit, _⟩ :=
    run.path
  exact (((SigPath.checked first).trans (SigPath.returned ret)).trans
    (SigPath.checked second)).trans (SigPath.returned exit)

/-- The original call and the two encoding tests, with the measured
checker and script-code arguments, reach the real indirect target. -/
def CheckerCall (hash signature key : List UInt8) (ptr address array : Word)
    (s t w : State) : Prop :=
  SignatureCall hash signature key ptr address array s t ∧
    AtChecker hash signature key ptr address array s t w ∧
    PairedSig t w ∧ Loaded permissions Images w.mem

/-- Every instruction from the handler to the checker, including
the pattern construction, scan and indirect call, pairs with Sail. -/
theorem checkerCall (images : Loaded permissions Images s.mem)
    (run : AtChecker hash signature key ptr address array s t w) :
    CheckerCall hash signature key ptr address array s t w := by
  obtain ⟨u, v, setup, tests, dispatch, _, _⟩ := run.path
  obtain ⟨entry, path⟩ := encodingSite setup
  have start := signatureCall images entry
  have ready := (path.trans (encodings tests)).trans (SigPath.checked dispatch)
  obtain ⟨kept, seen⟩ := SigPath.paired start.2.2.1 ready
  exact ⟨start, run, seen (by rw [run.pc]; decide), kept⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.encodingSite
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.encodings
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.checkerCall

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
