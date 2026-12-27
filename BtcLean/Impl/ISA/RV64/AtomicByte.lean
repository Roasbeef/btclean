import BtcLean.Impl.ISA.LibraryCovers
import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.RV64.CacheTableCode
import BtcLean.Impl.ISA.RV64.CoreShaBack
import BtcLean.Impl.ISA.RV64.CoreShaEntry
import BtcLean.Impl.ISA.RV64.Served

/-!
  # The contract for the atomic byte operations on RV64

  Core changes a mark of its signature cache with `__atomic_fetch_or_1` or
  `__atomic_fetch_and_1` from libatomic. The contract starts at the PLT stubs.
  A call may write any value to the byte at A0. The proofs do not depend on the
  value of a mark.

  Checked claims:
  * Every admitted call has a reply, so the contract is not vacuous.
-/

namespace BtcLean.Impl.ISA.RV64.AtomicByte

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open CoreSha (Back Below)

/-- A call of one of the two functions. -/
structure Ready (p : Permissions) (s : State) : Prop where
  /-- Control has reached a stub, which is mapped and executable. -/
  entry : ∃ k ∈ [CacheTableCode.fetchOr, .fetchAnd], s.pc = k.base ∧ Mapped k.base k.code s.mem ∧
    TextAccess p k.base k.code.size
  /-- The stack pointer has the alignment of the calling convention. -/
  aligned : (s.regs 2).toNat % 16 = 0
  /-- The return address is an instruction address. -/
  link : (s.regs 1).toNat % 2 = 0
  /-- The call may use 4 KiB below the stack pointer. -/
  scratch : Span p.readable (s.regs 2 - 4096) 4096 ∧ Span p.writable (s.regs 2 - 4096) 4096
  /-- The byte can be read and written and lies outside this stack. -/
  target : Span p.readable (s.regs 10) 1 ∧ Span p.writable (s.regs 10) 1 ∧ Below s (s.regs 10) 1

/-- The contract for both functions. -/
def library (p : Permissions) : Library where
  ready s := Ready p s
  reply s t := Back s t ∧ Changes [(s.regs 2 - 4096, 4096), (s.regs 10, 1)] s.mem t.mem

variable {p : Permissions} {s : State}

/-- Every admitted call has a reply. The contract is not vacuous. -/
theorem library_replies (_ : (library p).ready s) : ∃ t, (library p).reply s t :=
  ⟨⟨s.regs 1, s.regs, s.mem⟩, ⟨rfl, rfl, fun _ _ => rfl⟩, .refl⟩

end BtcLean.Impl.ISA.RV64.AtomicByte
