import BtcLean.Impl.ISA.Ranges
import BtcLean.Impl.ISA.X86.StackRoom

/-!
  # The memory ranges of the OP_SUCCESS scan on x86-64

  The scan runs in the frame of ExecuteWitnessScript, which has 67632 bytes
  below its stack pointer and 176 above. The script, the stack guard and the
  status word lie elsewhere.

  Checked claims:
  * The record names every range that the scan uses.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapscript

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The ranges that the scan uses. -/
structure ScanRoom (p : Permissions) (fs sp obj data err : Word) (n : Nat) : Prop where
  /-- The stack. -/
  room : StackRoom p 67632 176 0 sp
  /-- The guard can be read. -/
  tls : UserSpan p.readable (fs + 40#64) 8
  /-- The guard is not on the stack. -/
  away : Apart (sp - BitVec.ofNat 64 67632, 67808) (fs + 40#64, 8)
  /-- The script object is not on the stack. -/
  object : Apart (sp - BitVec.ofNat 64 67632, 67808) (obj, 32)
  /-- The script bytes are not on the stack. -/
  bytes : Apart (sp - BitVec.ofNat 64 67632, 67808) (data, n)
  /-- The status word is not on the stack. -/
  status : Apart (sp - BitVec.ofNat 64 67632, 67808) (err, 4)
  /-- The status pointer is not null. -/
  some : err ≠ 0
  /-- The status word can be written. -/
  own : UserSpan p.writable err 4

end BtcLean.Impl.ISA.X86.CoreTapscript
