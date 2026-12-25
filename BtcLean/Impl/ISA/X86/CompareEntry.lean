import BtcLean.Impl.ISA.Core.Memcmp
import BtcLean.Impl.ISA.LibraryCovers
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.X86.CoreShaBack
import BtcLean.Impl.ISA.X86.CoreShaEntry
import BtcLean.Impl.ISA.X86.Served
import BtcLean.Impl.ISA.X86.SysVEntry

/-!
  # The contract for memcmp in the x86-64 binary

  Bitcoin Core reaches memcmp through a stub in the procedure linkage table.
  The function itself is in the C library, outside the pinned binary. The
  contract states its result, its use of the stack and the registers that it
  keeps.

  Checked claims:
  * Every call that meets the entry conditions has a reply.
-/

namespace BtcLean.Impl.ISA.X86.Compare

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open CoreSha (Back Below)

/-- The linked address of the stub. -/
abbrev base : Word := coreAMD64MemcmpPLTBase

/-- A call of memcmp. -/
structure Ready (p : Permissions) (s : State) : Prop where
  /-- Control has reached the stub. -/
  pc : s.pc = base
  /-- The stub is mapped and executable. -/
  text : Mapped base coreAMD64MemcmpPLT s.mem ∧ UserSpan p.executable base coreAMD64MemcmpPLT.size
  /-- The SysV conditions, with 4 KiB below the return link. -/
  entry : SysVEntry p 4096 s
  /-- The first range can be read and lies outside this stack. -/
  left : UserSpan p.readable (s.regs 7) (s.regs 2).toNat ∧ Below s (s.regs 7) (s.regs 2).toNat
  /-- So can the second range. -/
  right : UserSpan p.readable (s.regs 6) (s.regs 2).toNat ∧ Below s (s.regs 6) (s.regs 2).toNat

/-- The contract for memcmp. The result is in EAX. -/
def library (p : Permissions) : Library where
  ready s := Ready p s
  reply s t := Back s t ∧ Changes [(s.regs 4 - 4096, 4096)] s.mem t.mem ∧
    Core.Memcmp.Response s.mem (s.regs 7) (s.regs 6) (s.regs 2).toNat (t.regs 0)

variable {p : Permissions} {s : State}

/-- Every admitted call has a reply. The contract is not vacuous. -/
theorem library_replies (_ : (library p).ready s) : ∃ t, (library p).reply s t := by
  obtain ⟨v, ok, -⟩ := Core.Memcmp.Response.canonical s.mem (s.regs 7) (s.regs 6)
    (s.regs 2).toNat
  refine ⟨{ pc := readLE s.mem (s.regs 4) 8
            regs := fun j => if j = 4 then s.regs 4 + 8 else if j = 0 then v
              else if j = dfSlot then 0 else s.regs j
            flags := s.flags
            mem := s.mem
            fsBase := s.fsBase }, ⟨rfl, rfl, fun j mem => ?_, rfl, ?_⟩, Changes.refl, ok⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp [State.directionFlag, dfSlot]

end BtcLean.Impl.ISA.X86.Compare
