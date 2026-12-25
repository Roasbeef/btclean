import BtcLean.Impl.ISA.Core.Memcmp
import BtcLean.Impl.ISA.LibraryCovers
import BtcLean.Impl.ISA.RV64.CoreShaBack
import BtcLean.Impl.ISA.RV64.CoreShaEntry
import BtcLean.Impl.ISA.RV64.Served
import BtcLean.Impl.ISA.SpendImages

/-!
  # The contract for memcmp on RV64

  Core calls memcmp through its PLT stub. The contract starts at the stub.
  The result is a C int whose sign gives the order of the two ranges.

  Checked claims:
  * Every admitted call has a reply, so the contract is not vacuous.
-/

namespace BtcLean.Impl.ISA.RV64.Compare

open BtcLean.Impl.Btcd.RiscV (Word State DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open CoreSha (Back Below)

/-- The linked address of the stub. -/
abbrev base : Word := coreRV64MemcmpPLTBase

/-- A call of memcmp. -/
structure Ready (p : Permissions) (s : State) : Prop where
  /-- Control has reached the stub. -/
  pc : s.pc = base
  /-- The stub is mapped and executable. -/
  text : Mapped base coreRV64MemcmpPLT s.mem ∧ TextAccess p base coreRV64MemcmpPLT.size
  /-- The stack pointer has the alignment of the calling convention. -/
  aligned : (s.regs 2).toNat % 16 = 0
  /-- The return address is an instruction address. -/
  link : (s.regs 1).toNat % 2 = 0
  /-- The call may use 4 KiB below the stack pointer. -/
  scratch : Span p.readable (s.regs 2 - 4096) 4096 ∧ Span p.writable (s.regs 2 - 4096) 4096
  /-- The first range can be read and lies outside this stack. -/
  left : Span p.readable (s.regs 10) (s.regs 12).toNat ∧
    Below s (s.regs 10) (s.regs 12).toNat
  /-- So can the second range. -/
  right : Span p.readable (s.regs 11) (s.regs 12).toNat ∧
    Below s (s.regs 11) (s.regs 12).toNat

/-- The contract for memcmp. The result is sign-extended to 64 bits. -/
def library (p : Permissions) : Library where
  ready s := Ready p s
  reply s t := Back s t ∧ Changes [(s.regs 2 - 4096, 4096)] s.mem t.mem ∧
    Core.Memcmp.Response s.mem (s.regs 10) (s.regs 11) (s.regs 12).toNat (t.regs 10) ∧
    ((t.regs 10).truncate 32).signExtend 64 = t.regs 10

variable {p : Permissions} {s : State}

/-- Every admitted call has a reply. The contract is not vacuous. -/
theorem library_replies (_ : (library p).ready s) : ∃ t, (library p).reply s t := by
  obtain ⟨v, ok, wide⟩ := Core.Memcmp.Response.canonical s.mem (s.regs 10) (s.regs 11)
    (s.regs 12).toNat
  refine ⟨⟨s.regs 1, fun j => if j = 10 then v else s.regs j, s.mem⟩,
    ⟨rfl, rfl, fun j mem => ?_⟩, Changes.refl, ok, wide⟩
  have : j ≠ 10 := by rintro rfl; revert mem; decide
  simp [this]

end BtcLean.Impl.ISA.RV64.Compare
