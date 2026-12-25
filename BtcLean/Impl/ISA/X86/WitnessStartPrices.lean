import BtcLean.Impl.ISA.X86.KeyHashRun

/-!
  # The heap that verifyWitnessProgram uses on x86-64
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

/-- Bounds for the calls that allocate. The function first builds a P2PKH script or an
error message of the parser, for at most `pay`. Later it copies the stack for at most
`copy`. -/
structure Prices (H : GoHeap) (pay copy : Nat) : Prop where
  /-- The P2PKH script. -/
  script : KeyHash.payCost H ≤ pay
  /-- An error of the parser with its message. -/
  message : ∀ n ≤ 128, H.charge n + H.charge 24 ≤ pay
  /-- The copy. -/
  stack : ∀ n ≤ 1000, H.charge (24 * n) ≤ copy

/-- What the function takes from the heap at most. -/
abbrev startCost (H : GoHeap) (pay copy : Nat) : Nat :=
  pay + (H.charge 96 + H.charge 24 + (copy + H.charge 24))

end BtcLean.Impl.ISA.X86.WitnessStart
