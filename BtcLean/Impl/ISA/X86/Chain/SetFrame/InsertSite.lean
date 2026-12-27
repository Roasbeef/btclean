import BtcLean.Impl.ISA.RV64.Chain.SetGrow
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # A call that inserts an outpoint into a set in Core on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Shape SetAt Since Given Holds)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- What the caller of the insertion provides. RDI is the set and RSI the outpoint. -/
structure InsertSite (p : Permissions) (H : Heap (UserData p)) (h : Word) (t : Shape)
    (key : Word → OutPoint) (k : OutPoint) (R : List (Word × Nat)) (c : Nat) (r : Nat → Word)
    (m1 m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4184#64, 4184)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack was in use before the set had a node. -/
  stackTaken : H.Owned m1 (r 4 - 4184#64) 4192
  /-- The place of the header. -/
  header : r 7 + 8#64 = h
  /-- The changes since then. -/
  before : Since H [] R c m1 m
  /-- The set. -/
  set : SetAt (user p) H h t key m1 m
  /-- The set is not on this part of the stack. -/
  gap : Apart (r 4 - 4184#64, 4192) (h, 40)
  /-- The outpoint is never written. -/
  given : Given (user p) 4 (r 6, 36)
  /-- Its value. -/
  holds : Holds (r 6) k m
  /-- One request succeeds. -/
  room : ∃ k, H.room m (k + 1)

end BtcLean.Impl.ISA.X86.Chain
