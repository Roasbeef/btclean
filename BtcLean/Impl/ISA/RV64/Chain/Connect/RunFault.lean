import BtcLean.Impl.ISA.RV64.Chain.Connect.RunState
import BtcLean.Impl.ISA.RV64.Chain.StateInvalid.RefusedState

/-!
# Where the loop of `ConnectBlock` refuses a block

The loop has five checks. After a failure the function goes to the code that writes the verdict and
a line of the log.

Checked claims:

* `txState_part`: the state object of the transaction is in the frame.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)

/-- The check that has failed. -/
inductive RunFault where
  /-- `CheckTxInputs`. -/
  | inputs
  /-- The sum of the fees. -/
  | fees
  /-- The relative locks. -/
  | locks
  /-- The cost of the signature operations. -/
  | cost
  /-- `CheckInputScripts`. -/
  | scripts

/-- The offset of the code for the rejection. -/
def RunFault.offset : RunFault → Nat
  | .inputs => 7488
  | .fees => 7314
  | .locks => 7698
  | .cost => 6686
  | .scripts => 7042

/-- The state object of the transaction in the frame. -/
abbrev txState (r : Nat → Word) : Word := r 2 - 496#64

/-- The object is in the stack. -/
theorem txState_part {r : Nat → Word} :
    Part (txState r, 72) (r 2 - 1051696#64, 1051696) := by
  unfold txState
  region

/-- What the code for the rejection finds in the state object of the transaction. After a check with
a state object there is a reason. Its texts are apart from the ranges `G` of the view and of
`ConnectBlock`, because these ranges were in use before that check or are apart from the new
blocks. What was in use at the entry, outside the view `V₀`, was still in use before that check.
Some of the codes also use registers of `u` that the loop has set, the hash of the transaction
and the empty vector of script checks. -/
def RunFault.Finds (fault : RunFault) (p : Permissions) (H : Heap (Data p)) (r u : Nat → Word)
    (V₀ : List (Word × Nat)) (m : Memory) (G : List (Word × Nat)) (heap : Memory) : Prop :=
  match fault with
  | .inputs => (∃ m₁ F, RefusedState p H (txState r) F m₁ heap ∧
      (∀ g ∈ G, g ∈ F ∨ H.Owned m₁ g.1 g.2) ∧ ∀ x, H.taken m x → Outside V₀ x → H.taken m₁ x) ∧
      u 22 = r 2 - 456#64 ∧ u 23 = r 2 - 488#64 ∧ Shown p.readable 1 (u 8 + 57#64, 32)
  | .scripts => (∃ m₁ F, RefusedState p H (txState r) F m₁ heap ∧
      (∀ g ∈ G, g ∈ F ∨ H.Owned m₁ g.1 g.2) ∧ ∀ x, H.taken m x → Outside V₀ x → H.taken m₁ x) ∧
      Shown p.readable 1 (u 8 + 57#64, 32) ∧ readLE heap (r 2 - 2152#64) 8 = 0#64 ∧
      readLE heap (r 2 - 2144#64) 8 = 0#64
  | .fees => EmptyState p H (txState r) heap ∧ u 16 = r 2 - 4208#64
  | .locks => EmptyState p H (txState r) heap
  | .cost => True

end BtcLean.Impl.ISA.RV64.Chain
