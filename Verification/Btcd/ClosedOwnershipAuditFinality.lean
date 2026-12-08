import ClosedOwnershipCheck
import Audit
import GoAudit
import EndToEnd
import Proof
import Unix
import BtcdGoose

/-!
  # Closed-ownership audit of the finality Go proofs

  Runs the check of `ClosedOwnershipCheck.lean` over every declaration of the
  finality snapshot: `BtcdGoose`, `Unix`, `Proof`, `EndToEnd` and the two audit
  modules `Audit` and `GoAudit`. The build of this module fails if one of them
  takes a closed entailment of owned state as a hypothesis. The spend-path
  proofs are checked by `ClosedOwnershipAudit.lean`.
-/

/-- The modules of the finality snapshot. -/
def closedOwnershipFinalityRoots : List Lean.Name :=
  [`BtcdGoose, `Unix, `Proof, `EndToEnd, `Audit, `GoAudit]

open Lean Elab Command in
run_cmd liftCoreM do
  ClosedOwnership.requireImported "Verification/Btcd" []
    ["BtcdGoose", "Unix", "Proof", "EndToEnd", "Audit", "GoAudit"]
  ClosedOwnership.runAudit (fun m => closedOwnershipFinalityRoots.contains m.getRoot) []
