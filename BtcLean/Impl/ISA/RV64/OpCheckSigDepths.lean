import BtcLean.Impl.ISA.RV64.OpCheckSigFrame

/-!
  # The stack that the RV64 CHECKSIG opcode needs
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.ISA.RV64.Digest (Service)

/-- The stack area of the opcode covers all its callees. -/
structure Depths (p : Permissions) (H : GoHeap) (S V E : Service) (a : StackArea) : Prop where
  /-- The stack area is available. -/
  held : a.Held p H
  /-- It covers the signature check and errors.As. -/
  deep : 424 + S.depth + V.depth ≤ a.depth ∧ E.depth ≤ a.depth
  /-- The hash call covers the frames of the earlier steps. -/
  hash : 296 ≤ S.depth
  /-- The frame has 1056 bytes. The caller's link and five argument slots
  follow. -/
  top : 1104 ≤ a.top

end BtcLean.Impl.ISA.RV64.OpCheckSig
