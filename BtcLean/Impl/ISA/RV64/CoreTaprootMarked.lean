import BtcLean.Impl.ISA.RV64.CoreTaprootStart

/-!
  # The marks of the annex in RV64 VerifyWitnessProgram

  After the annex test, the execution data says whether there is an annex
  and holds its hash. The number of the other items chooses the key path or
  the script path.

  Checked claims:
  * `Marked` names the state at that point.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Script.Sighash.Taproot (shaAnnex)
open CoreScriptHash (VerifySite)
open CoreSpend hiding Linked
open CoreWitness
open ShaReply (argument)

/-- The local variables once the marks are set: the unset fields of the
execution data, the size field of the empty script and those that never
change. -/
def markedCells (C : ProgramCall) : List (Word × Nat × Word) :=
  [(552#64, 1, 0), (585#64, 1, 0), (626#64, 1, 0), (672#64, 1, 0)] ++ (176#64, 8, 0) :: C.cells

/-- The state after the marks for `c` items besides the annex. -/
structure Marked {p : Permissions} (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (vec src : Word) (C : ProgramCall) (mine : List (Word × Nat)) (k c : Nat)
    (annex : Option (List UInt8)) (v : State) : Prop where
  /-- One item leads to the key path and more to the script path. -/
  site : VerifySite (C.marking vec src c) (programEntry + (if c = 1 then 1014 else 928)) v
  /-- The annex fields are set. -/
  checked : readLE v.mem (C.sp + 592#64) 1 = 1
  /-- The next byte tells whether there is an annex. -/
  present : readLE v.mem (C.sp + 593#64) 1 = if annex.isSome then 1 else 0
  /-- The hash of the annex. -/
  digest : ∀ a, annex = some a → argument v.mem (C.sp + 594#64) 32#64 = shaAnnex a
  /-- The frame. -/
  state : FrameState H S base start programShape C.sp C.rest mine k v.mem (markedCells C) []

end BtcLean.Impl.ISA.RV64.CoreTaproot
