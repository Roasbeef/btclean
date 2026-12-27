import BtcLean.Impl.ISA.RV64.Chain.TempScript
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Numeral

/-!
  # The type `Expected`

  This type belongs to `HeightCopy.lean`:
  the script for the height in ContextualCheckBlock of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Later Since TempScript)
open Wide

/-- The local script object 440 bytes below the return address has the bytes `script`. -/
structure Expected (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (m : Memory)
    (spent : Nat) (script : List UInt8) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  desk : Desk p r u heap
  /-- The script. -/
  text : TempScript (user p) H (r 4 - 440#64) script (r 4 - 440#64) heap
  /-- The script fits the object. -/
  few : script.length ≤ 28
  /-- So far only the stack and new blocks have changed. -/
  since : Since H [] [room r] spent m heap
  /-- Fixed bytes have their old values. -/
  same : Later (user p) m heap
  /-- The script. -/
  u14 : u 14 = r 4 - 440#64

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
