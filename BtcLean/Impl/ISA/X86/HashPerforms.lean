import BtcLean.Impl.ISA.X86.HashReplied

/-!
  # A library that runs btcd's hash functions on x86-64

  The proofs about the callers do not depend on the origin of the hashes. They need only this
  record. The machine code of the functions meets it, and so does the specification.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The library `own` answers the legal calls of the hash functions, and no other calls. -/
structure Performs (own : Library) (p : Permissions) (H : GoHeap) : Prop where
  /-- Every admitted call is legal. -/
  asked : ∀ s, own.ready s → HashAsked p H s
  /-- Every legal call is admitted and has a reply. -/
  serves : ∀ s, HashAsked p H s → own.ready s ∧ ∃ t, own.reply s t
  /-- Every reply is right. -/
  replied : ∀ s t, own.reply s t → HashReplied p H s t

end BtcLean.Impl.ISA.X86
