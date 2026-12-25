import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.WireImages
import BtcLean.Impl.ISA.X86.WireLends

/-!
  # What WriteVarBytes and WriteTxOut assume on x86-64

  Both writers get a buffer like BtcEncode does. They only need their own code
  in addition.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages

/-- The two writers and their deferred functions. -/
def writerTexts : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64WriteVarBytesBase, btcdAMD64WriteVarBytes),
    (btcdAMD64WriteVarBytesDeferBase, btcdAMD64WriteVarBytesDefer),
    (btcdAMD64WriteTxOutBase, btcdAMD64WriteTxOut),
    (btcdAMD64WriteTxOutDeferBase, btcdAMD64WriteTxOutDefer)]

/-- The code is loaded, and the library serves the calls with `d` bytes of
stack. -/
structure Writers (p : Permissions) (lib : Library) (H : GoHeap) (d fee : Nat) (I : Word → Prop)
    (start : Memory) : Prop extends Lends p lib H d fee I start where
  /-- The code of the writers and of their deferred functions. -/
  writers : ∀ t ∈ writerTexts, Linked p I start t

end BtcLean.Impl.ISA.X86.Wire
