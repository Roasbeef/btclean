import BtcLean.Impl.ISA.RV64.CoreFrameState
import BtcLean.Impl.ISA.RV64.CoreProgramCall

/-!
  # The return of VerifyWitnessProgram on RV64

  Checked claims:
  * The definition states what the caller sees: the result, the status, its
    own registers and the storage.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open CoreSpend hiding Linked

/-- The state of the caller after VerifyWitnessProgram. -/
structure ProgramDone (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (C : ProgramCall) (mine : List (Word × Nat)) (k : Nat)
    (value status : Word) (v : State) : Prop where
  /-- The return. -/
  site : CallSite (C.sp + 800#64) C.g C.back v
  /-- The return value. -/
  value : v.regs 10 = value
  /-- The status word. -/
  status : readLE v.mem C.err 4 = status
  /-- The storage. -/
  work : HeapWork H S base v.mem mine k
  /-- The changes since the entry. -/
  trail : ∃ news, HeapTrail H (programShape.range C.sp :: C.rest) start v.mem news

end BtcLean.Impl.ISA.RV64.CoreWitness
