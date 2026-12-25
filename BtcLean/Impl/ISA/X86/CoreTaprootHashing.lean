import BtcLean.Impl.ISA.X86.CoreShaLibrary
import BtcLean.Impl.ISA.X86.CoreTaprootSite

/-!
  # The hash of the annex on x86-64

  Checked claims:
  * The context, the frame and the registers are stated for each point
    between two calls of the hash functions.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open Witness

/-- The local variables after the test for the annex. -/
def markCells (C : ProgramCall) (n : Nat) : List (Word × Nat × Word) :=
  (528#64, 1, 0) :: (561#64, 1, 0) :: (602#64, 1, 0) :: (648#64, 1, 0) :: (32#64, 8, word n) ::
    (140#64, 4, 0) :: C.building

/-- The state while the annex is hashed. R12 has the address of the last
item. -/
structure Hashing (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (fs vec src : Word) (C : ProgramCall) (mine : List (Word × Nat)) (k n : Nat) (pc : Word)
    (bytes : List UInt8) (u : State) : Prop where
  /-- The registers. -/
  site : Site C fs vec src pc u
  /-- The last item. -/
  last : u.regs 12 = src + word (24 * n)
  /-- The hash context. -/
  context : Core.Sha.Buffered u.mem (C.sp + 416#64) bytes
  /-- The address of the context. -/
  object : readLE u.mem (C.sp + 24#64) 8 = C.sp + 416#64
  /-- The frame and the storage. -/
  frame : FrameState H S base start programShape C.sp C.rest mine k u.mem (markCells C n) []

end BtcLean.Impl.ISA.X86.CoreTaproot
