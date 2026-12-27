import BtcLean.Impl.ISA.RV64.Chain.Reject
import BtcLean.Impl.ISA.RV64.Chain.RootKnown
import BtcLean.Impl.ISA.RV64.Chain.RootReject.RootFaultRegs

/-!
  # The type `RootFaultKnown`

  This type belongs to `RootReject.lean`:
  the rejections of `CheckMerkleRoot` in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

/-- The ranges of a rejection. -/
abbrev rootDesk (r : Nat → Word) : List (Word × Nat) :=
  [(r 11, 72), (r 2 - 120#64, 32), (r 2 - 88#64, 32), below (r 2 - 160#64)]

/-- The state records the rejection and the strings of the function still exist. -/
structure RootFaultKnown (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The registers. -/
  regs : RootFaultRegs cell r u
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- The state and the strings. -/
  record : ∃ x y : Text, x.at_ = r 2 - 120#64 ∧ y.at_ = r 2 - 88#64 ∧
    Recorded p H (rootDesk r) (r 11) 5#64 4 [y, x] m heap

end BtcLean.Impl.ISA.RV64.Chain
