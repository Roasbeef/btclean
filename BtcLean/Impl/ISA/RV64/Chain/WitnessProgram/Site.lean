import BtcLean.Impl.ISA.RV64.Chain.HeldScript

/-!
# The arguments of Core's witness program test

`CScript::IsWitnessProgram(int& version, std::vector<unsigned char>& program)`
gets the script at A0, the place for the version at A1 and the vector for the
program at A2. Its callers pass a vector without a block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- A call of the function. It uses 4192 bytes of stack. -/
structure ProgramSite (p : Permissions) (H : Heap (Data p)) (r : Nat → Word)
    (bytes : List UInt8) (s : Word) (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the allocator. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4192#64, 4192)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4192#64) 4192
  /-- The place for the version. -/
  version : Owned p.readable p.writable 4 (r 11, 4)
  /-- It is in use. -/
  versionTaken : H.Owned m (r 11) 4
  /-- The vector for the program. -/
  object : Owned p.readable p.writable 8 (r 12, 24)
  /-- It is in use. -/
  objectTaken : H.Owned m (r 12) 24
  /-- The vector has no block. -/
  first : readLE m (r 12) 8 = 0#64
  /-- The script. -/
  script : HeldScript p H (r 10) bytes s m
  /-- The stack is apart from the version. -/
  offVersion : Apart (r 2 - 4192#64, 4192) (r 11, 4)
  /-- The stack is apart from the vector. -/
  offObject : Apart (r 2 - 4192#64, 4192) (r 12, 24)
  /-- The stack is apart from the script object. -/
  offScript : Apart (r 2 - 4192#64, 4192) (r 10, 32)
  /-- The stack is apart from the bytes of the script. -/
  offText : Apart (r 2 - 4192#64, 4192) (s, bytes.length)
  /-- The version is apart from the vector. -/
  versionObject : Apart (r 11, 4) (r 12, 24)
  /-- The version is apart from the script object. -/
  versionScript : Apart (r 11, 4) (r 10, 32)
  /-- The version is apart from the bytes of the script. -/
  versionText : Apart (r 11, 4) (s, bytes.length)
  /-- There is room for the program. -/
  room : ∃ k, H.room m (k + bytes.length)

end BtcLean.Impl.ISA.RV64.Chain
