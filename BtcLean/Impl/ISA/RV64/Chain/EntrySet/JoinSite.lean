import BtcLean.Impl.ISA.RV64.Chain.EntrySet.PointersAt
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.Cover

/-!
  # A call that inserts an index entry into a set in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- What the caller provides. A0 is the set and A1 leads to the address `k`. -/
structure JoinSite (p : Permissions) (lib : Library) (H : Heap (Data p)) (h k : Word)
    (t : Shape) (key : Word → Word) (r : Nat → Word) (m : Memory) : Prop where
  /-- The functions outside the proof. -/
  cover : IndexCover p lib H
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4272#64, 4272)
  /-- It is in use. -/
  stackTaken : H.Owned m (r 2 - 4272#64) 4272
  /-- The set. -/
  set : PointersAt p H h t key m
  /-- The stack is apart from the set. -/
  gap : ∀ q ∈ setParts h t.list, Apart (r 2 - 4272#64, 4272) q
  /-- The object starts with the function that compares. -/
  r10 : r 10 + 8#64 = h
  /-- The place of the address. -/
  shown : Shown p.readable 8 (r 11, 8)
  /-- It is in use. -/
  taken : H.Owned m (r 11) 8
  /-- It is not on the stack. -/
  away : Apart (r 2 - 4272#64, 4272) (r 11, 8)
  /-- The address. -/
  value : readLE m (r 11) 8 = k
  /-- There is room for a node. -/
  room : ∃ k, H.room m (k + 1)

end BtcLean.Impl.ISA.RV64.Chain
