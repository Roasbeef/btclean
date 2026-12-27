import BtcLean.Impl.ISA.LoopHoard

/-!
  # The heap budget for one opcode of btcd's script loop

  Each opcode takes a bounded amount from the heap. The loop reserves the same
  amount for every opcode. An opcode with a VERIFY form first does the work of
  the plain opcode and then the work of OP_VERIFY.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.ISA.Loop (PaysGrowth)

/-- The amount `inner` pays for each opcode without its VERIFY form, and `fee`
pays for each opcode. The script has at most `len` bytes, and a hash function
takes at most `cost`. -/
structure LoopFees (H : GoHeap) (len grow cost inner fee : Nat) : Prop where
  /-- Three failed pops and the push of a number. -/
  number : 3 * H.charge 24 + H.charge 9 ≤ inner
  /-- A hash and its array. -/
  hash : H.charge 20 + cost ≤ inner
  /-- An error with a message. A push of up to 128 bytes costs less. -/
  message : ∀ n ≤ 128, H.charge n + H.charge 24 ≤ inner
  /-- A longer array of the open conditionals. The reserve `grow` for each new word pays a part
  of it. -/
  conditions : PaysGrowth H len grow inner
  /-- The work of OP_VERIFY. -/
  verify : ∀ n ≤ 29, inner + (H.charge 24 + H.charge n + H.charge 24) ≤ fee

end BtcLean.Impl.ISA.RV64.Loop
