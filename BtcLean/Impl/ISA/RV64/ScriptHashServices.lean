import BtcLean.Impl.ISA.RV64.GoBox
import BtcLean.Impl.ISA.RV64.GoTable
import BtcLean.Impl.ISA.RV64.GoType
import BtcLean.Impl.ISA.RV64.GrowList
import BtcLean.Impl.ISA.RV64.Hash160
import BtcLean.Impl.ISA.RV64.HashObject
import BtcLean.Impl.ISA.RV64.OpCheckSigCalls

/-!
  # The library calls of a P2SH spend on RV64

  This record lists the contracts of the calls that Execute makes beside the
  code that the proofs run. It contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.ISA.RV64.Digest (Service)

/-- The contracts. The first four are allocations of the Go runtime, and
`convert` is its allocation for one Boolean. -/
structure Services (p : Permissions) (lib : Library) (H : GoHeap) (S V E : Service)
    (e fee e' fee' k : Nat) : Prop where
  /-- Errors go to the heap. -/
  boxes : Boxes p lib H
  /-- The copy of the stack headers. -/
  tables : MakesTables p lib H
  /-- The longer script list. -/
  grow : GrowsList p lib H
  /-- The digest of the redeem script. -/
  make : CreatesHash p lib H
  /-- The Boolean of OP_EQUAL. -/
  makes : GoType.Makes p lib H k
  /-- Hash160. -/
  hash : Hashes160 p lib H e fee
  /-- The hash functions of the signature hash. -/
  covers : Digest.Covers p H S e' fee'
  /-- The calls of OP_CHECKSIG. -/
  calls : OpCheckSig.Calls p lib H S V E e' fee'

end BtcLean.Impl.ISA.RV64.ScriptHash
