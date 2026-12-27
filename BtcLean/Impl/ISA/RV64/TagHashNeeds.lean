import BtcLean.Impl.ISA.RV64.GoMove
import BtcLean.Impl.ISA.RV64.GoType
import BtcLean.Impl.ISA.RV64.ShaCalls
import BtcLean.Impl.ISA.RV64.TagHashCode
import BtcLean.Impl.ISA.RV64.TagLookup

/-!
  # The surroundings of TaggedHash on RV64

  TaggedHash needs its code and that of its callees, the table of tag hashes
  and a library that serves the SHA-256 methods and the runtime.
-/

namespace BtcLean.Impl.ISA.RV64.TagHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Stub (newJump singleJump)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The linked code that a run of TaggedHash executes. -/
def codes : List (Word × Array (BitVec 8)) :=
  [(btcdRV64TaggedHashBase, btcdRV64TaggedHash),
    (btcdRV64HashSetBytesBase, btcdRV64HashSetBytes),
    lookJump, singleJump, resetJump, writeJump, sumJump, newJump, HashSet.moveJump,
    (btcdRV64MapAccess2FastStrBase, btcdRV64MapAccess2FastStr),
    (btcdRV64Sha256Base, btcdRV64Sha256), (btcdRV64ShaResetBase, btcdRV64ShaReset),
    (btcdRV64ShaWriteBase, btcdRV64ShaWrite), (btcdRV64ShaSumBase, btcdRV64ShaSum),
    (btcdRV64NewObjectBase, btcdRV64NewObject), (btcdRV64MemmoveBase, btcdRV64Memmove)]

/-- What a run of TaggedHash needs. Each library call may use `depth` bytes of
stack, and Sum takes at most `fee` from the heap. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat)
    (I : Word → Prop) (start : Memory) : Prop where
  /-- The code is linked. -/
  code : ∀ t ∈ codes, Linked p I start t
  /-- The library serves the calls of the SHA-256 package. -/
  sha : ShaCalls p lib H depth fee
  /-- The library serves the allocator. -/
  makes : GoType.Makes p lib H depth
  /-- The library serves runtime.memmove. -/
  moves : Moves p lib
  /-- The library serves the lookup of a tag. -/
  looks : Looks p lib H depth
  /-- The descriptor of the hash type. -/
  hash : Constant p I start (GoType.hash.base, GoType.hash.image)
  /-- The descriptor of the map type. -/
  type : Constant p I start (btcdRV64TagMapTypeBase, btcdRV64TagMapType)
  /-- The package variable with the address of the table. -/
  cell : Span (fun x => p.readable x ∧ I x) btcdRV64PrecomputedTags 8
  /-- The table of tag hashes. -/
  tags : TagMap p I start (readLE start btcdRV64PrecomputedTags 8)
  /-- The zero value that the lookup returns for an unknown key. -/
  zero : Span (fun x => p.readable x ∧ I x) btcdRV64ZeroValue 32

end BtcLean.Impl.ISA.RV64.TagHash
