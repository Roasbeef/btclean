import BtcLean.Impl.ISA.RV64.CoreShaService
import BtcLean.Impl.ISA.Changes

/-!
  # The entry to a function called by RV64 SignatureHash

  Every service has its return address in RA. It may use 4 KiB below
  the stack pointer.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSha

open BtcLean.Impl.Btcd.RiscV (Word State DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

/-- A range apart from the stack that the call may use. -/
def Below (s : State) (a : Word) (n : Nat) : Prop :=
  DisjointRead (s.regs 2 - 4096) 4096 a n

/-- The conditions shared by every entry. -/
structure Entry (p : Permissions) (s : State) (k : Service) : Prop where
  /-- Control has reached the linked entry. -/
  pc : s.pc = k.base
  /-- The linked bytes are mapped and executable. -/
  text : Mapped k.base k.code s.mem ∧ TextAccess p k.base k.code.size
  /-- The stack pointer has the alignment of the calling convention. -/
  aligned : (s.regs 2).toNat % 16 = 0
  /-- The return address is an instruction address. -/
  link : (s.regs 1).toNat % 2 = 0
  /-- The service may use 4 KiB below the stack pointer. -/
  scratch : Span p.readable (s.regs 2 - 4096) 4096 ∧ Span p.writable (s.regs 2 - 4096) 4096

end BtcLean.Impl.ISA.RV64.CoreSha
