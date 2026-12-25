import BtcLean.Impl.ISA.X86.CoreTaprootHashing
import BtcLean.Script.Sighash.Taproot

/-!
  # The execution data after the test for the annex on x86-64

  Checked claims:
  * The marks and the hash of the annex are those of the reference.
  * One remaining item is at the start of the key path, and more are at the
    start of the script path.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Script.Sighash.Taproot (shaAnnex)
open ShaReply (argument)
open Witness

/-- The state after the test for the annex. The execution data holds the
annex, and `n` other items remain. -/
structure Marked (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (fs vec src : Word) (C : ProgramCall) (mine : List (Word × Nat)) (k n : Nat)
    (annex : Option (List UInt8)) (u : State) : Prop where
  /-- The registers. -/
  site : Site C fs vec src (if n = 1 then programEntry + 1481 else programEntry + 1402) u
  /-- The execution data has its first two fields. -/
  checked : readLE u.mem (C.sp + 568#64) 1 = 1
  /-- The mark of the annex. -/
  present : readLE u.mem (C.sp + 569#64) 1 = if annex.isSome then 1 else 0
  /-- The hash of the annex. -/
  digest : ∀ a, annex = some a → argument u.mem (C.sp + 570#64) 32#64 = shaAnnex a
  /-- The frame and the storage. -/
  frame : FrameState H S base start programShape C.sp C.rest mine k u.mem (markCells C n) []

end BtcLean.Impl.ISA.X86.CoreTaproot
