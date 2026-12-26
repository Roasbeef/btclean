import BtcLean.Impl.ISA.RV64.LoopCalls
import BtcLean.Impl.ISA.RV64.WitnessStartAsked

/-!
  # The needs of the call of verifyWitnessProgram on RV64

  This module only has the premises for the code, the stack and the heap. The state
  of the engine is not among them.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.WitnessStart (StartCode)

/-- What the call needs. The builder of the key hash script may use `e` bytes of stack
for its calls, and the hash function `depth` bytes. The amount `turn` pays for the errors
of the parser, and `copy` for a copy of the stack. -/
structure VerifyNeeds (j : Job) (lib : Library) (e depth fee turn copy : Nat) : Prop where
  /-- The code of the function and of its callees. -/
  code : ∀ v m, j.extra v.I m → StartCode (ground j v m) lib e depth fee
  /-- The stack. -/
  deep : 712 ≤ j.need ∧ e + 528 ≤ j.need ∧ depth + 384 ≤ j.need
  /-- A valid assertion cache is there for each memory with room for the key hash
  script. -/
  cached : ∀ m, WitnessKeyHash.payCost j.H ≤ j.H.room m → writerAssert.Cached j.p j.H m
  /-- The errors of the parser. -/
  turns : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ turn
  /-- A copy of the stack. -/
  copies : ∀ n ≤ 1000, j.H.charge (24 * n) ≤ copy

/-- What the call may take from the heap. -/
def verifyPrice (H : GoHeap) (turn copy : Nat) : Nat :=
  WitnessKeyHash.payCost H + turn + H.charge 96 + H.charge 24 + copy + H.charge 24

end BtcLean.Impl.ISA.RV64.Loop
