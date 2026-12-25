import BtcLean.Impl.ISA.CachedHashes
import BtcLean.Impl.ISA.MultisigCall
import BtcLean.Impl.ISA.RV64.SegwitDigest

/-!
  # What a signature opcode needs in a version-zero witness program on RV64

  The engine at `vm` holds the amount of the spent output and a pointer to the
  three cached hashes of the transaction. NewEngine takes the cache from its
  caller.

  The proofs of the RV64 opcodes do not follow the assertion cache of the Go
  runtime from step to step. The heap has room only while this cache is valid,
  as in the strict view of the bump allocator.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Script (SpendContext)

/-- The values of the engine for the BIP143 signature hash. A library call gets
`d` bytes of stack and takes at most `fee` from the heap. -/
structure SegwitGiven (p : Permissions) (lib : Library) (H : GoHeap) (d fee : Nat)
    (I : Word → Prop) (ctx : SpendContext) (vm : Word) (start : Memory) : Prop where
  /-- The code and the services. -/
  tools : SegwitHash.Tools p lib H d fee I start
  /-- The amount of the spent output. -/
  amount : UInt64.ofBitVec (readLE start (vm + 416) 8) = ctx.amount
  /-- The engine has cached hashes. -/
  present : readLE start (vm + 96) 8 ≠ 0
  /-- They belong to the transaction. -/
  hashes : CachedHashes (Seen p I) start (readLE start (vm + 96) 8) ctx.tx.body
  /-- Every memory with room for the hash has a valid assertion cache. -/
  cached : ∀ m, SegwitHash.cost H fee ≤ H.room m → writerAssert.Cached p H m

end BtcLean.Impl.ISA.RV64
