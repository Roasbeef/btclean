import BtcLean.Impl.ISA.HeapScript
import BtcLean.Impl.ISA.HeapWork
import BtcLean.Impl.ISA.X86.HeapLibrary
import BtcLean.Impl.ISA.X86.Slots

/-!
  # The memory of x86-64 EvalChecksig between two calls

  The record states the storage in use, the script code, the checker
  pointer and the saved words of the frame.

  Checked claims:
  * The guard and the caller's registers have fixed slots.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions}

/-- The words that the helper's epilogue reads. -/
def bodySaved (g : Nat → Word) (guard : Word) : List (Word × Word) :=
  [(120, guard), (136, g 3), (144, g 5), (152, g 12), (160, g 13), (168, g 14), (176, g 15)]

/-- What the memory satisfies between two calls of the helper. -/
structure HelperMemory (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (mine : List (Word × Nat)) (k : Nat) (g : Nat → Word) (sp fs checker data : Word) (cap : Nat)
    (code : List UInt8) (m : Memory) : Prop where
  /-- The storage in use. -/
  work : HeapWork H S base m (scriptBlocks data cap ++ mine) k
  /-- The script code. -/
  script : HeapScript m (sp + 48#64) data cap code
  /-- The checker object. -/
  checker : readLE m sp 8 = checker
  /-- The caller's registers and the guard. -/
  saved : Slots m sp (bodySaved g (readLE base (fs + 40#64) 8))

end BtcLean.Impl.ISA.X86.CheckSig
