import BtcLean.Impl.ISA.CachedHashes
import BtcLean.Impl.ISA.MultisigCall
import BtcLean.Impl.ISA.Spend.BodyAligned
import BtcLean.Impl.ISA.X86.SegwitTools

/-!
  # What a signature opcode needs in a version-zero witness program

  The engine at `vm` holds the amount of the spent output and a pointer to the
  three cached hashes of the transaction. NewEngine takes the cache from its
  caller. OP_CHECKSIG builds another verifier than for a legacy script.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend.TxRead (Aligned)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (SpendContext)

/-- The code of the constructor and of the verify method that OP_CHECKSIG uses
only in a witness program. -/
def OpCheckSig.witnessTexts : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64NewBaseSegwitSigVerifierBase, btcdAMD64NewBaseSegwitSigVerifier),
    (btcdAMD64VerifySegwitV0Base, btcdAMD64VerifySegwitV0)]

/-- The values of the engine for the BIP143 signature hash. A library call gets
`d` bytes of stack and takes at most `fee` from the heap. -/
structure SegwitGiven (p : Permissions) (lib : Library) (H : GoHeap) (d fee : Nat)
    (I : Word → Prop) (ctx : SpendContext) (vm : Word) (start : Memory) : Prop where
  /-- The code and the services. -/
  tools : SegwitHash.Tools p lib H d fee I start
  /-- The code of the verifier. -/
  verifier : ∀ t ∈ OpCheckSig.witnessTexts, Linked p I start t
  /-- The parts of the transaction are aligned. -/
  lined : Aligned start (vm + 8)
  /-- The amount of the spent output. -/
  amount : UInt64.ofBitVec (readLE start (vm + 416) 8) = ctx.amount
  /-- The engine has cached hashes. -/
  present : readLE start (vm + 96) 8 ≠ 0
  /-- They belong to the transaction. -/
  hashes : CachedHashes (Seen p I) start (readLE start (vm + 96) 8) ctx.tx.body

end BtcLean.Impl.ISA.X86
