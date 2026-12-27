import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinView
import BtcLean.Impl.ISA.RV64.Chain.StateInvalid.EmptyState

/-!
# The state object after a refusal

A check that refuses a transaction writes a result code and two texts into the state object. The
texts can have blocks on the heap. The caller reads them and then destroys them.

Checked claims:

* `refuseRoom`: the room for the texts of one refusal. This is a definition.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)

/-- The room on the heap that a refusal may use for its texts. -/
def refuseRoom : Nat := 64

/-- The state object at `a` has the mode invalid and two short texts. Their blocks were not in use
in the memory `m0`, and they are apart from each other and from the ranges `F`. -/
structure RefusedState (p : Permissions) (H : Heap (Data p)) (a : Word) (F : List (Word × Nat))
    (m0 m : Memory) : Prop where
  /-- The mode is invalid. -/
  mode : readLE m a 4 = 1#64
  /-- The object is in use. -/
  taken : H.Owned m a 72
  /-- The reason and the message. -/
  texts : ∃ n k bs cs, StringAt p H (a + 8#64) n bs m ∧ StringAt p H (a + 40#64) k cs m ∧
    n + 1 ≤ 57344 ∧ k + 1 ≤ 57344 ∧ (∀ q ∈ bs ++ cs, Unused H m0 q ∧ ∀ f ∈ F, Apart f q) ∧
      ∀ q ∈ cs, ∀ r ∈ bs, Apart q r

end BtcLean.Impl.ISA.RV64.Chain
