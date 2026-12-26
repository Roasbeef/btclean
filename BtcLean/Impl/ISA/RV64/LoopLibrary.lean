import BtcLean.Impl.ISA.RV64.GoBox
import BtcLean.Impl.ISA.RV64.GoConcat
import BtcLean.Impl.ISA.RV64.GoConcatFour
import BtcLean.Impl.ISA.RV64.GoMove
import BtcLean.Impl.ISA.RV64.GoTable
import BtcLean.Impl.ISA.RV64.GoType
import BtcLean.Impl.ISA.RV64.GrowList
import BtcLean.Impl.ISA.RV64.GrowWords
import BtcLean.Impl.ISA.RV64.Hash160
import BtcLean.Impl.ISA.RV64.HashCalls
import BtcLean.Impl.ISA.RV64.HashObject
import BtcLean.Impl.ISA.RV64.ShaCalls

/-!
  # The library calls of btcd's script loop on RV64

  The proofs do not follow the instructions of the Go runtime and of the hash
  packages. They assume contracts for these calls. This module collects the
  contracts of all calls that the loop and the opcodes make. The signature
  opcodes have more contracts of their own.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

/-- The contracts of the library calls. A hash function may use `depth` bytes of
stack and take `cost` from the heap. The same stack bound holds for the
allocator. -/
structure LoopLibrary (p : Permissions) (lib : Library) (H : GoHeap) (depth cost : Nat) :
    Prop where
  /-- The runtime converts a script error to an interface. -/
  boxes : Boxes p lib H
  /-- It joins two strings. -/
  two : Concats p lib H
  /-- It joins four strings. -/
  four : JoinsFour p lib H
  /-- It moves bytes. -/
  moves : Moves p lib
  /-- It allocates byte slices. -/
  slices : Allocates p lib H
  /-- It allocates arrays of slice records. -/
  tables : MakesTables p lib H
  /-- It allocates small objects. -/
  makes : GoType.Makes p lib H depth
  /-- It allocates the 20 bytes of a hash. -/
  digest : CreatesHash p lib H
  /-- It copies the array of the open conditionals to a longer one. -/
  words : GrowsWords p lib H
  /-- It copies the list of scripts to a longer one. -/
  list : GrowsList p lib H
  /-- RIPEMD-160, SHA-1 and the allocation of 32 bytes. -/
  hashes : HashCalls p lib H depth cost
  /-- SHA-256. -/
  sha : ShaCalls p lib H depth cost
  /-- Hash160. -/
  hash160 : Hashes160 p lib H depth cost

end BtcLean.Impl.ISA.RV64.Loop
