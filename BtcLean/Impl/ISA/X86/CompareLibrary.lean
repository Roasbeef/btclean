import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.Core.Memcmp
import BtcLean.Impl.ISA.CoreStackImages
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.X86.CoreShaBack
import BtcLean.Impl.ISA.X86.Served
import BtcLean.Impl.ISA.X86.SysVEntry

/-!
  # The memcmp import of x86-64 EvalScript

  EQUAL compares two elements of the same size with memcmp. Its code is
  in the C library and stays outside the proof. A call may only change
  the 4 KiB below the return link.

  Checked claims:
  * Every admitted call has at least one reply.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open CoreSha (Back)

/-- The contract for memcmp. RDI and RSI are the two ranges and RDX is
their size. The sign of EAX is the result. -/
def compareLibrary (p : Permissions) : Library where
  ready s := s.pc = coreAMD64MemcmpPLTBase ∧ SysVEntry p 4096 s ∧
    UserSpan p.readable (s.regs 7) (s.regs 2).toNat ∧
    UserSpan p.readable (s.regs 6) (s.regs 2).toNat ∧
    DisjointRead (s.regs 4 - 4096) 4104 (s.regs 7) (s.regs 2).toNat ∧
    DisjointRead (s.regs 4 - 4096) 4104 (s.regs 6) (s.regs 2).toNat
  reply s t := Back s t ∧ Changes [(s.regs 4 - 4096, 4096)] s.mem t.mem ∧
    Core.Memcmp.Response s.mem (s.regs 7) (s.regs 6) (s.regs 2).toNat (t.regs 0)

/-- Every admitted call has a reply. The contract is not vacuous. -/
theorem compareLibrary_replies {p : Permissions} {s : State} :
    ∃ t, (compareLibrary p).reply s t := by
  obtain ⟨ret, answer⟩ :=
    Core.Memcmp.Response.possible s.mem (s.regs 7) (s.regs 6) (s.regs 2).toNat
  refine ⟨{ pc := readLE s.mem (s.regs 4) 8
            regs := fun j => if j = 4 then s.regs 4 + 8 else if j = 0 then ret
              else if j = dfSlot then 0 else s.regs j
            flags := s.flags
            mem := s.mem
            fsBase := s.fsBase }, ⟨rfl, rfl, ?_, rfl, ?_⟩, .refl, answer⟩
  · intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp [State.directionFlag, dfSlot]

end BtcLean.Impl.ISA.X86
