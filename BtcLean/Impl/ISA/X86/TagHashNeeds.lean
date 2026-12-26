import BtcLean.Impl.ISA.X86.GoCopies
import BtcLean.Impl.ISA.X86.GoType
import BtcLean.Impl.ISA.X86.ShaCalls
import BtcLean.Impl.ISA.X86.TagLookup

/-!
  # The surroundings of TaggedHash on x86-64

  TaggedHash needs its code and that of its callees, the table of tag hashes
  and a library that serves the SHA-256 methods and the runtime.
-/

namespace BtcLean.Impl.ISA.X86.TagHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The linked code that a run of TaggedHash executes. -/
def codes : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64TaggedHashBase, btcdAMD64TaggedHash),
    (btcdAMD64HashSetBytesBase, btcdAMD64HashSetBytes),
    (btcdAMD64MapAccess2FastStrBase, btcdAMD64MapAccess2FastStr),
    (btcdAMD64Sha256Base, btcdAMD64Sha256), (btcdAMD64ShaResetBase, btcdAMD64ShaReset),
    (btcdAMD64ShaWriteBase, btcdAMD64ShaWrite), (btcdAMD64ShaSumBase, btcdAMD64ShaSum),
    (btcdAMD64NewObjectBase, btcdAMD64NewObject), (btcdAMD64MemmoveBase, btcdAMD64Memmove)]

/-- What a run of TaggedHash needs. Each library call may use `depth` bytes of
stack, and Sum takes at most `fee` from the heap. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat)
    (I : Word → Prop) (start : Memory) : Prop where
  /-- Permitted addresses are canonical. -/
  user : Canonical p
  /-- The code is linked. -/
  code : ∀ t ∈ codes, Linked p I start t
  /-- The library serves the calls of the SHA-256 package. -/
  sha : ShaCalls p lib H depth fee
  /-- The library serves the allocator. -/
  makes : GoType.Makes p lib H depth
  /-- The library serves runtime.memmove. -/
  copies : Copies p lib H
  /-- The library serves the lookup of a tag. -/
  looks : Looks p lib H depth
  /-- The descriptor of the hash type. -/
  hash : Constant p I start (GoType.hash.base, GoType.hash.image)
  /-- The descriptor of the map type. -/
  type : Constant p I start (btcdAMD64TagMapTypeBase, btcdAMD64TagMapType)
  /-- The package variable with the address of the table. -/
  cell : Span (fun x => p.readable x ∧ I x) btcdAMD64PrecomputedTags 8
  /-- The table of tag hashes. -/
  tags : TagMap p I start (readLE start btcdAMD64PrecomputedTags 8)
  /-- The zero value that the lookup returns for an unknown key. -/
  zero : Span (fun x => p.readable x ∧ I x) btcdAMD64ZeroValue 32

end BtcLean.Impl.ISA.X86.TagHash
