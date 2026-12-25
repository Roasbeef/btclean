import BtcLean.Impl.ISA.RV64.CoreProgramExit
import BtcLean.Impl.ISA.RV64.CoreTaprootCommitCode
import BtcLean.Impl.ISA.RV64.CoreTaprootData

/-!
  # The state of RV64 VerifyWitnessProgram before the run of a tapscript

  The key commits to the script and the leaf has the tapscript version. The
  function next copies the script, adds up the size of the witness and calls
  ExecuteWitnessScript.

  Checked claims:
  * This module states a contract. It has no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreScriptHash (VerifySite)
open CoreSpend hiding Linked
open CoreWitness

/-- The local variables before the run: three marks that are not set, the
size field of the empty script and the constants of the call. -/
def leafCells (C : ProgramCall) : List (Word × Nat × Word) :=
  (585#64, 1, 0) :: (626#64, 1, 0) :: (672#64, 1, 0) :: (176#64, 8, 0) :: C.cells

/-- The commitment holds and the leaf has the tapscript version. Besides the
annex there are `n + 2` items. The tapscript `script` is the one before the
last. -/
structure Leaf (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (vec src : Word) (C : ProgramCall) (mine : List (Word × Nat)) (k n : Nat)
    (annex : Option (List UInt8)) (script : List UInt8) (u : State) : Prop where
  /-- The registers. -/
  site : VerifySite (C.committing vec src (n + 2) (src + word (24 * n))
    (src + word (24 * (n + 1)))) (programEntry + 1542) u
  /-- The execution data. -/
  data : TapData u.mem C.sp annex script
  /-- The frame and the storage. -/
  frame : FrameState H S base start programShape C.sp C.rest mine k u.mem (leafCells C) []

end BtcLean.Impl.ISA.RV64.CoreTaproot
