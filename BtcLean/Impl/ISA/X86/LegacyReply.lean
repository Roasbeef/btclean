import BtcLean.Crypto.Hash256
import BtcLean.Impl.ISA.RV64.DeletionRunning
import BtcLean.Impl.ISA.ShaReply
import BtcLean.Impl.ISA.X86.GoNew

/-!
  # The result of calcSignatureHash on x86-64

  Checked claims:
  * The bytes of the hash lie at the returned pointer.
-/

namespace BtcLean.Impl.ISA.X86.Legacy

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Serialize

/-- The registers `r` hold the slice of a new buffer with the 32 bytes of
`hash`. -/
structure Hashed (p : Permissions) (H : GoHeap) (hash : Hash256) (r : Nat → Word)
    (m heap : Memory) : Prop where
  /-- The length. -/
  len : r 3 = 32
  /-- The capacity. -/
  room : r 1 = 32
  /-- The bytes. -/
  bytes : ShaReply.argument heap (r 0) 32 = hash.val
  /-- The buffer is new. -/
  new : New p H (r 0) 32 m heap

/-- The bytes of the hash. -/
theorem Hashed.stored {p : Permissions} {H : GoHeap} {hash : Hash256} {r : Nat → Word}
    {m heap : Memory} (h : Hashed p H hash r m heap) :
    RV64.Deletion.Stored (r 0) hash.val heap := by
  rw [← h.bytes]
  generalize (32 : Word) = n
  intro i hi
  simp [ShaReply.argument]

end BtcLean.Impl.ISA.X86.Legacy
