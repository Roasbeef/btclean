import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.CoreHashImages
import BtcLean.Impl.ISA.CoreSignatureImages

/-!
  # Writes that avoid the RV64 secp256k1 context

  The code of libsecp256k1 reads its static context through a pointer. A
  write elsewhere leaves both unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.XOnly

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.EvalImages

/-- The data that the calls need is clear of the listed ranges. -/
structure Avoids (rs : List (Word × Nat)) : Prop where
  /-- The entry of the global offset table. -/
  got : Clear rs coreRV64SecpContextGOTBase 8
  /-- The pointer. -/
  slot : Clear rs coreRV64SecpContextSlotBase 8
  /-- The context. -/
  context : Clear rs coreRV64SecpContextBase coreRV64SecpContextLoaded.size

end BtcLean.Impl.ISA.RV64.XOnly
