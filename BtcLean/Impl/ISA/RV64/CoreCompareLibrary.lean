import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.Core.Memcmp
import BtcLean.Impl.ISA.RV64.CoreShaBack
import BtcLean.Impl.ISA.RV64.CoreShaEntry
import BtcLean.Impl.ISA.RV64.Served

/-!
  # The memcmp import of RV64 EvalScript

  EQUAL compares two elements of the same size with memcmp. Its code is
  in the C library and stays outside the proof. A call may only change
  the 4 KiB below the stack pointer. The result is a 32-bit integer,
  which the calling convention extends by its sign.

  Checked claims:
  * Every admitted call has at least one reply.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (State)
open BtcLean.Impl.ISA.SpendImages
open CoreSha (Back Below)

/-- The contract for memcmp. A0 and A1 are the two ranges and A2 is their
length. -/
def compareLibrary (p : Permissions) : Library where
  ready s := s.pc = coreRV64MemcmpPLTBase ∧
    ((s.regs 2).toNat % 16 = 0 ∧ (s.regs 1).toNat % 2 = 0 ∧
      Span p.readable (s.regs 2 - 4096) 4096 ∧ Span p.writable (s.regs 2 - 4096) 4096) ∧
    Span p.readable (s.regs 10) (s.regs 12).toNat ∧
    Span p.readable (s.regs 11) (s.regs 12).toNat ∧
    Below s (s.regs 10) (s.regs 12).toNat ∧ Below s (s.regs 11) (s.regs 12).toNat
  reply s t := Back s t ∧ Changes [(s.regs 2 - 4096, 4096)] s.mem t.mem ∧
    Core.Memcmp.Response s.mem (s.regs 10) (s.regs 11) (s.regs 12).toNat (t.regs 10) ∧
    ((t.regs 10).truncate 32).signExtend 64 = t.regs 10

/-- Every admitted call has a reply. The contract is not vacuous. -/
theorem compareLibrary_replies {p : Permissions} {s : State} :
    ∃ t, (compareLibrary p).reply s t := by
  obtain ⟨ret, answer, wide⟩ :=
    Core.Memcmp.Response.canonical s.mem (s.regs 10) (s.regs 11) (s.regs 12).toNat
  refine ⟨⟨s.regs 1, fun j => if j = 10 then ret else s.regs j, s.mem⟩,
    ⟨rfl, rfl, fun j mem => ?_⟩, .refl, answer, wide⟩
  refine ite_eq_right fun eq => ?_
  subst eq
  revert mem
  decide

end BtcLean.Impl.ISA.RV64
