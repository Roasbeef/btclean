import BtcLean.Impl.ISA.X86.Chain.HashPairs
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The type `MerkleCover`

  This type belongs to `MerkleRoot.lean`:
  Core's `ComputeMerkleRoot` on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.ISA.RV64 (Permissions)
open Wide

/-- What the caller promises about the library functions. -/
structure MerkleCover (p : Permissions) (lib : Library) (H : Heap (UserData p)) : Prop where
  /-- The double hash of pairs. -/
  pairs : lib.Covers (pairLibrary p)
  /-- The allocator. -/
  heaps : lib.Covers (heapLibrary (native H))

end BtcLean.Impl.ISA.X86.Chain
