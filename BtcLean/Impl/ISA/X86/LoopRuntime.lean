import BtcLean.Impl.ISA.X86.GrowWords
import BtcLean.Impl.ISA.X86.HashCalls
import BtcLean.Impl.ISA.X86.LoopFees
import BtcLean.Impl.ISA.X86.LoopJoin
import BtcLean.Impl.ISA.X86.OpCheckSigCalls
import BtcLean.Impl.ISA.X86.PayToHashConcat

/-!
  # The library calls of btcd's script loop on x86-64

  The proof about the loop covers btcd's own code. The Go runtime, the hash
  functions and the secp256k1 package stay outside the proof. This structure
  lists what the loop assumes about them, for all opcodes together.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The library serves every call of the loop. -/
structure Runtime (p : Permissions) (lib : Library) (H : GoHeap) (f : Fees) : Prop where
  /-- The calls of the signature opcodes. They include the allocator, the copy
  and the comparison of memory and the conversion of errors. -/
  signing : ∀ I m, OpCheckSig.Calls p lib H f.stack f.parse f.sha f.check f.ask I m
  /-- The runtime joins two strings. -/
  joins : PayToHash.Concats p lib H f.stack
  /-- The runtime joins four strings. -/
  joinsFour : JoinsFour p lib H f.stack
  /-- The runtime moves the open conditionals to a longer array. -/
  grows : GrowsWords p lib H f.stack
  /-- SHA-1, RIPEMD-160 and the arrays for the digests. -/
  hashes : HashCalls p lib H f.stack f.stack f.hash
  /-- SHA-256. -/
  sums : ShaCalls p lib H f.stack f.hash
  /-- The hash of HASH160. -/
  hash160 : PayToHash.Hashes160 p lib H f.stack f.hash

end BtcLean.Impl.ISA.X86.Loop
