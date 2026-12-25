import BtcLean.Impl.ISA.X86.WitnessHashFrame

/-!
  # A linked x86-64 routine that hashes

  Core builds each tagged hash in a routine of its own. All of them keep
  a hash context in the frame and call the same services. A routine is
  given by its linked bytes and by the size of its stack block, which is
  its frame, the return link of a call and the 4 KiB that the call may
  use.
-/

namespace BtcLean.Impl.ISA.X86.Hasher

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Eval.WitnessHash (below)

/-- A linked routine and its stack block. -/
structure Routine where
  /-- The linked entry. -/
  base : Word
  /-- The linked bytes. -/
  code : Array (BitVec 8)
  /-- The size of the frame plus 4104 bytes. -/
  size : Nat
  /-- The block includes the stack used by calls. -/
  room : 4104 ≤ size := by decide

/-- The stack block, measured from the bottom of the frame. -/
abbrev Routine.zone (R : Routine) : Word × Nat := (below.1, R.size)

/-- Every offset range lies in the stack block. -/
abbrev Within (R : Routine) (os : List (Word × Nat)) : Prop := StackBlock.Within R.zone os

/-- A readable user address. -/
abbrev user (p : Permissions) (x : Word) : Prop := x.toNat < 2 ^ 47 ∧ p.readable x

/-- A readable caller range outside the stack block. -/
abbrev Foreign (R : Routine) (p : Permissions) (sp a : Word) (n : Nat) : Prop :=
  StackBlock.Foreign (user p) R.zone sp a n

end BtcLean.Impl.ISA.X86.Hasher
