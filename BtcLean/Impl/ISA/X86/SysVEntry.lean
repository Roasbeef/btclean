import BtcLean.Impl.ISA.X86.CheckedBlock
import BtcLean.Impl.ISA.X86.Direction

/-!
  # The entry to an x86-64 library function

  The caller has pushed its return link on an aligned stack and cleared
  the direction flag. The function may use a given number of bytes below
  that link.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The SysV conditions at a function entry with `depth` bytes of stack. -/
structure SysVEntry (p : Permissions) (depth : Nat) (s : State) : Prop where
  /-- The stack has the SysV alignment after the call. -/
  aligned : (s.regs 4).toNat % 16 = 8
  /-- The return link is readable and canonical. -/
  link : UserSpan p.readable (s.regs 4) 8 ∧ (readLE s.mem (s.regs 4) 8).toNat < 2 ^ 47
  /-- The direction flag is clear. -/
  direction : s.directionFlag = false
  /-- The function may use the stack below the link. -/
  scratch : UserSpan p.readable (s.regs 4 - BitVec.ofNat 64 depth) depth ∧
    UserSpan p.writable (s.regs 4 - BitVec.ofNat 64 depth) depth

end BtcLean.Impl.ISA.X86
