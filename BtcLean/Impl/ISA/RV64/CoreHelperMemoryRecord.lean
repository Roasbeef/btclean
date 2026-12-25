import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.RV64.CoreHelperFrame
import BtcLean.Impl.ISA.RV64.CoreStackFrame
import BtcLean.Impl.ISA.ScriptStays
import BtcLean.Impl.ISA.X86.Slots

/-!
  # The record `HelperMemory`

  What the memory satisfies between two calls of the helper.

  Checked claims: none. The module only states the type for `CoreHelperMemory`.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open StackBlock (spots)
open X86 (Slots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {cell data a x : Word} {rs mine : List (Word × Nat)} {k n cap : Nat}
  {E : HelperCall} {code : List UInt8}

/-- What the memory satisfies between two calls of the helper. -/
structure HelperMemory (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (mine : List (Word × Nat)) (k : Nat) (E : HelperCall) (data : Word) (cap : Nat)
    (code : List UInt8) (m : Memory) : Prop where
  /-- The storage in use. -/
  work : HeapWork H S base m (scriptBlocks data cap ++ mine) k
  /-- The script code. -/
  script : HeapScript m (E.sp + 56#64) data cap code
  /-- The caller's registers, its return address and the guard. -/
  saved : Slots m E.sp (helperSaved E.g (readLE base E.cell 8) E.back)

end BtcLean.Impl.ISA.RV64.CoreSpend
