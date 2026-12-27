import BtcLean.Impl.ISA.RV64.Chain.InlineReason
import BtcLean.Impl.ISA.RV64.Chain.TxReject.TxFault
import BtcLean.Impl.ISA.X86.Chain.TxFrame

/-!
  # The type `TxFaultKnown`

  This type belongs to `TxReject.lean`:
  the rejections of CheckTransaction in Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Later Text TxFault)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The offset of the string object with the reason below the return address. -/
def faultSlot : TxFault → Word
  | .duplicate => 168#64
  | _ => 136#64

/-- The register with the address of the short text of the reason. -/
def faultMark : TxFault → Nat
  | .duplicate => 14
  | _ => 5

/-- The ranges of a rejection. -/
abbrev txDesk (c : TxFault) (r : Nat → Word) : List (Word × Nat) :=
  [(r 6, 72), (r 4 - faultSlot c, 32), (r 4 - 104#64, 32), (r 4 - 4552#64, 4288)]

/-- The state records the rejection and the strings of the function still exist. -/
structure TxFaultKnown (p : Permissions) (H : Heap (UserData p)) (c : TxFault) (r : Nat → Word)
    (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 264#64
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The address of the short text of the message. -/
  u3 : u 3 = r 4 - 88#64
  /-- The address of the short text of the reason. -/
  mark : u (faultMark c) = r 4 - faultSlot c + 16#64
  /-- The result false. -/
  u0 : u 0 = 0#64
  /-- The code. -/
  code : Linked p CoreBlockAMD64.image heap
  /-- Read-only bytes are the same. -/
  later : Later (user p) m heap
  /-- The state and the strings. -/
  record : ∃ x y : Text, x.at_ = r 4 - faultSlot c ∧ y.at_ = r 4 - 104#64 ∧ y.blocks = [] ∧
    Settled H (txDesk c r) (r 6) 1#64 3 [y, x] m heap

end BtcLean.Impl.ISA.X86.Chain
