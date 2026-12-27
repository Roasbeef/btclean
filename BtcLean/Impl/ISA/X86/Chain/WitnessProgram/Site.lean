import BtcLean.Impl.ISA.RV64.Chain.HeldScript
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
# The arguments of Core's witness program test on x86-64

`CScript::IsWitnessProgram(int& version, std::vector<unsigned char>& program)`
gets the script at RDI, the place for the version at RSI and the vector for the
program at RDX. Its callers pass a vector without a block.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (HeldScript)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A call of the function. It uses 4184 bytes of stack. -/
structure ProgramSite (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word)
    (bytes : List UInt8) (s : Word) (m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the allocator. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4184#64, 4184)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack and the return address are in use. -/
  stackTaken : H.Owned m (r 4 - 4184#64) 4192
  /-- The place for the version. -/
  version : Owned (reads p) (writes p) 4 (r 6, 4)
  /-- It is in use. -/
  versionTaken : H.Owned m (r 6) 4
  /-- The vector for the program. -/
  object : Owned (reads p) (writes p) 8 (r 2, 24)
  /-- It is in use. -/
  objectTaken : H.Owned m (r 2) 24
  /-- The vector has no block. -/
  first : readLE m (r 2) 8 = 0#64
  /-- The script. -/
  script : HeldScript (user p) H (r 7) bytes s m
  /-- The stack is apart from the version. -/
  offVersion : Apart (r 4 - 4184#64, 4192) (r 6, 4)
  /-- The stack is apart from the vector. -/
  offObject : Apart (r 4 - 4184#64, 4192) (r 2, 24)
  /-- The stack is apart from the script object. -/
  offScript : Apart (r 4 - 4184#64, 4192) (r 7, 32)
  /-- The stack is apart from the bytes of the script. -/
  offText : Apart (r 4 - 4184#64, 4192) (s, bytes.length)
  /-- The version is apart from the vector. -/
  versionObject : Apart (r 6, 4) (r 2, 24)
  /-- The version is apart from the script object. -/
  versionScript : Apart (r 6, 4) (r 7, 32)
  /-- The version is apart from the bytes of the script. -/
  versionText : Apart (r 6, 4) (s, bytes.length)
  /-- There is room for the program. -/
  room : ∃ k, H.room m (k + bytes.length)

end BtcLean.Impl.ISA.X86.Chain
