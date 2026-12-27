import BtcLean.Impl.ISA.LoopWitnessItems
import BtcLean.Impl.ISA.RV64.WitnessStartAsk
import BtcLean.Impl.ISA.RV64.WitnessStartTools

/-!
  # What verifyWitnessProgram needs after setStack on RV64

  The function checks the items on the main stack and returns. For this it needs its code, the
  stack area and the witness.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.ISA.Loop (Witnessed)

/-- The code, the stack area and the witness of a call. The builder of the key hash script may
use `e` bytes of stack for its calls, and the hash function `depth` bytes. -/
structure Settled (A : Ask) (lib : Library) (e depth fee : Nat) : Prop where
  /-- The code and the library, for more inputs and in a later memory. -/
  code : ∀ J m, (∀ x, A.G.I x → m x = A.G.start x) → StartCode (A.G.later J m) lib e depth fee
  /-- The stack covers all callees. -/
  deep : 328 ≤ A.d ∧ e + 144 ≤ A.d ∧ depth ≤ A.d
  /-- The witness. -/
  witness : Witnessed A.G.p A.G.I A.G.start A.wit A.items

end BtcLean.Impl.ISA.RV64.WitnessStart
