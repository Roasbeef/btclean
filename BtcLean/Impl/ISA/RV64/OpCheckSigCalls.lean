import BtcLean.Impl.ISA.RV64.CloneRun
import BtcLean.Impl.ISA.RV64.DoubleHashRun
import BtcLean.Impl.ISA.RV64.OpCheckSigRun

/-!
  # The library calls of the RV64 CHECKSIG opcode

  The proof of btcd's opcodeCheckSig covers the instructions of the txscript,
  wire and chainhash packages and of encoding/binary. This module lists the
  calls that remain: the Go runtime, the SHA-256 methods, errors.As and the
  secp256k1 package.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.RV64.Digest (Service)

/-- The contracts of the remaining calls. A call that the double hash makes may
use `e` bytes of stack and take `fee` from the heap. -/
structure Calls (p : Permissions) (lib : Library) (H : GoHeap) (S V E : Service) (e fee : Nat) :
    Prop where
  /-- The runtime moves bytes. -/
  moves : Moves p lib
  /-- The runtime allocates byte slices. -/
  slices : Allocates p lib H
  /-- The runtime allocates the 32 bytes of a signature hash. -/
  hash : Creates p lib H
  /-- The runtime allocates the tables and records of a transaction copy. -/
  tables : MakesTables p lib H
  /-- The runtime allocates a SHA-256 digest. -/
  digest : GoType.Makes p lib H e
  /-- The SHA-256 methods. -/
  sha : ShaWrites p lib H e fee
  /-- The pool of small buffers. -/
  pool : Wire.Pool p lib H e
  /-- The runtime keeps its cache of type assertions valid. The heap counts the
  cache among its records, so this is a property of a heap with room. -/
  cached : ∀ m : Memory, 0 < H.room m → writerAssert.Cached p H m
  /-- The parsers for signatures and public keys. -/
  parses : Ecdsa.Parses p lib H V
  /-- The check of an ECDSA signature by CheckSignature. -/
  checks : SigCache.Checks p lib H V
  /-- The runtime converts a script error to an interface. -/
  boxes : Boxes p lib H
  /-- The runtime allocates the target of errors.As. -/
  target : MakesTarget p lib H
  /-- The function errors.As. -/
  classifies : Classifies p lib H E

/-- The double hash runs from machine code. -/
theorem Calls.hashes {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {e fee : Nat}
    (calls : Calls p lib H S V E e fee) (covers : Digest.Covers p H S e fee) :
    Digest.Hashes p lib H S :=
  Digest.hashes_run covers calls.cached calls.digest calls.sha calls.pool

end BtcLean.Impl.ISA.RV64.OpCheckSig
