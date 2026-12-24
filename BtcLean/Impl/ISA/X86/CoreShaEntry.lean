import BtcLean.Impl.ISA.X86.CoreShaService
import BtcLean.Impl.ISA.X86.CheckedBlock
import BtcLean.Impl.ISA.Changes

/-!
  # The entry to a linked hash function

  Every service has the receiver in RDI and a return link on the stack.
  It may use 4 KiB below that link.
-/

namespace BtcLean.Impl.ISA.X86.CoreSha

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The private stack below the return link and the link itself. -/
def Below (s : State) (a : Word) (n : Nat) : Prop :=
  DisjointRead (s.regs 4 - 4096) 4104 a n

/-- The conditions shared by every entry. RDI is the receiver. -/
structure Entry (p : Permissions) (s : State) (k : Service) : Prop where
  /-- Control has reached the linked entry. -/
  pc : s.pc = k.base
  /-- The linked bytes are mapped and executable. -/
  text : Mapped k.base k.code s.mem ∧ UserSpan p.executable k.base k.code.size
  /-- The stack has the SysV alignment after the call. -/
  aligned : (s.regs 4).toNat % 16 = 8
  /-- The return link is readable and canonical. -/
  link : UserSpan p.readable (s.regs 4) 8 ∧ (readLE s.mem (s.regs 4) 8).toNat < 2 ^ 47
  /-- The direction flag is clear. -/
  direction : s.directionFlag = false
  /-- The service may use 4 KiB below the link. -/
  scratch : UserSpan p.readable (s.regs 4 - 4096) 4096 ∧
    UserSpan p.writable (s.regs 4 - 4096) 4096
  /-- The receiver is readable, writable and apart from that stack. -/
  receiver : UserSpan p.readable (s.regs 7) 104 ∧ UserSpan p.writable (s.regs 7) 104 ∧
    Below s (s.regs 7) 104

end BtcLean.Impl.ISA.X86.CoreSha
