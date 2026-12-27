import BtcLean.Impl.ISA.RV64.Chain.MerkleFrame
import BtcLean.Impl.ISA.X86.Chain.MerkleFrame.CallView
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The type `MerkleSite`

  This type belongs to `MerkleFrame.lean`:
  the state of Core's merkle computation on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (RootSite)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- What the caller provides. The vector at `v` holds `n` hashes in a block for `cap` hashes
at `b`. RDX is null or leads to the byte for the flag. -/
structure MerkleSite (p : Permissions) (H : Heap (UserData p)) (v b : Word) (n cap : Nat)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. The return address is on
  it. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4312#64, 4320)
  /-- The vector object. -/
  vector : Owned (reads p) (writes p) 8 (v, 24)
  /-- The place of the result. -/
  result : Owned (reads p) (writes p) 1 (r 7, 32)
  /-- The place of the flag. -/
  flag : r 2 = 0#64 ∨ Owned (reads p) (writes p) 1 (r 2, 1) ∧ H.Owned m (r 2) 1 ∧
    Apart (r 4 - 4312#64, 4320) (r 2, 1) ∧ Apart (v, 24) (r 2, 1) ∧ Apart (r 7, 32) (r 2, 1) ∧
    Apart (b, 32 * cap) (r 2, 1)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 4 - 4312#64) 4320
  /-- So is the object. -/
  vectorTaken : H.Owned m v 24
  /-- So is the place of the result. -/
  resultTaken : H.Owned m (r 7) 32
  /-- The ranges are apart. -/
  one : Apart (r 4 - 4312#64, 4320) (v, 24)
  /-- The same for the block. -/
  two : Apart (r 4 - 4312#64, 4320) (b, 32 * cap)
  /-- The same for the object and the block. -/
  three : Apart (v, 24) (b, 32 * cap)
  /-- The same for the result. -/
  four : Apart (r 4 - 4312#64, 4320) (r 7, 32)
  /-- See above. -/
  five : Apart (v, 24) (r 7, 32)
  /-- See above. -/
  six : Apart (b, 32 * cap) (r 7, 32)
  /-- A block for twice as many hashes is not too large. -/
  small : 64 * n ≤ largeLimit
  /-- The function gets the vector. -/
  r6 : r 6 = v

variable {p : Permissions} {H : Heap (UserData p)} {v b : Word} {n cap : Nat} {r : Nat → Word}
  {m : Memory}

/-- The same in the terms of the RV64 proofs. -/
theorem MerkleSite.view (site : MerkleSite p H v b n cap r m) :
    RootSite (user p) H v b n cap (callView r) m := by
  obtain ⟨_, _, stack, vector, result, flag, stackTaken, vectorTaken, resultTaken, one, two,
    three, four, five, six, small, r6⟩ := site
  constructor
  all_goals
    try rw [view_stack]
    first | assumption | rfl

end BtcLean.Impl.ISA.X86.Chain
