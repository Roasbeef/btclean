import BtcLean.Impl.ISA.LoopHolds

/-!
  # What stays the same while btcd runs one script

  An opcode proof has premises of its own, for example on the transaction, on
  linked code or on type descriptors. All of them are facts about fixed bytes.
  The loop carries them as one condition and does not look inside.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (Context)

/-- The run of one script. -/
structure Job where
  /-- The access rights. -/
  p : Permissions
  /-- The view of the Go runtime on its heap. -/
  H : GoHeap
  /-- The context of the Script rule. -/
  ctx : Context
  /-- The objects of the loop. -/
  pl : Place
  /-- The premises of the opcode proofs on a set of inputs and their values. -/
  extra : (Word → Prop) → Memory → Prop
  /-- What one opcode takes from the heap at most. -/
  fee : Nat
  /-- The stack that an opcode needs below its frame base. -/
  need : Nat

end BtcLean.Impl.ISA.Loop
