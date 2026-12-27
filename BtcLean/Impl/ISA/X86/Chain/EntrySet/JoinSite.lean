import BtcLean.Impl.ISA.RV64.Chain.IndexSet
import BtcLean.Impl.ISA.X86.Chain.IndexAdd.Cover

/-!
  # A call that inserts an index entry into a set in Core on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Shape PointersAt setParts)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- What the caller provides. RDI is the set and RSI leads to the address `k`. -/
structure JoinSite (p : Permissions) (lib : Library) (H : Heap (UserData p)) (h k : Word)
    (t : Shape) (key : Word → Word) (r : Nat → Word) (m : Memory) : Prop where
  /-- The functions outside the proof. -/
  cover : IndexCover p lib H
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4232#64, 4232)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack is in use. The return address belongs to it. -/
  stackTaken : H.Owned m (r 4 - 4232#64) 4240
  /-- The set. -/
  set : PointersAt (user p) H h t key m
  /-- The stack is apart from the set. -/
  gap : ∀ q ∈ setParts h t.list, Apart (r 4 - 4232#64, 4240) q
  /-- The object starts with the function that compares. -/
  r7 : r 7 + 8#64 = h
  /-- The place of the address. -/
  shown : Shown (reads p) 8 (r 6, 8)
  /-- It is in use. -/
  taken : H.Owned m (r 6) 8
  /-- It is not on the stack. -/
  away : Apart (r 4 - 4232#64, 4240) (r 6, 8)
  /-- The address. -/
  value : readLE m (r 6) 8 = k
  /-- There is room for a node. -/
  room : ∃ k, H.room m (k + 1)

end BtcLean.Impl.ISA.X86.Chain
