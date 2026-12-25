import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.CoreHashImages
import BtcLean.Impl.ISA.CoreSignatureImages

/-!
  # Writes that avoid the x86-64 secp256k1 context

  The code of libsecp256k1 reads its static context through a pointer. A
  write elsewhere leaves both unchanged.
-/

namespace BtcLean.Impl.ISA.X86.XOnly

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.EvalImages

/-- The data that the calls need is clear of the listed ranges. -/
structure Avoids (rs : List (Word × Nat)) : Prop where
  /-- The pointer. -/
  slot : Clear rs coreAMD64SecpContextSlotBase 8
  /-- The context. -/
  context : Clear rs coreAMD64SecpContextBase coreAMD64SecpContextLoaded.size

end BtcLean.Impl.ISA.X86.XOnly
