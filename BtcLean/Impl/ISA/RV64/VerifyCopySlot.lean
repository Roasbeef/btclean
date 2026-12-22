import BtcLean.Impl.ISA.RV64.VerifyCopyTransfer

/-!
  # Filling a slot in the RV64 saved stack

  The linked verifier reloads the item length after the allocation.
  The header must leave both the source bounds and the resolved
  jump slot intact.

  Checked claims:
  * Every nonempty push through 520 bytes reaches the cursor test.
  * Only pushes of at least two bytes use the resolved memmove call.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {bias sp guard buf fn : Word} {n : Nat} {s : State} {response : State → Option State}

open BtcLean.Impl.ISA.SpendImages

/-- The copy loop takes its one-byte or bulk path, publishes the entire
element and advances both slots. It uses the PLT entry only on the
bulk path, with the original resolution preserved by the header writes. -/
theorem copyElement (pc : s.pc = bias + coreRV64VerifyScriptBase + 772)
    (mapped : Text.Mapped (bias + coreRV64VerifyScriptBase) verdictCode s.mem)
    (ex : TextAccess p (bias + coreRV64VerifyScriptBase) verdictCode.size)
    (safe : DisjointRead (s.regs 21) 24 (bias + coreRV64VerifyScriptBase) verdictCode.size)
    (read : Span p.readable (s.regs 22) 24) (src : (s.regs 22).toNat % 8 = 0)
    (write : Span p.writable (s.regs 21) 24) (aligned : (s.regs 21).toNat % 8 = 0)
    (input : Span p.readable buf n) (space : Span p.writable (s.regs 10) n)
    (apart : DisjointRead (s.regs 10) n buf n)
    (source : DisjointRead (s.regs 21) 24 (s.regs 22) 24)
    (target : DisjointRead (s.regs 10) n (s.regs 21) 24)
    (live : Live r sp guard s.regs) (len : s.regs 25 = word n)
    (top : sp.toNat % 16 = 0) (pos : 0 < n) (bound : n ≤ 520)
    (first : readLE s.mem (s.regs 22) 8 = buf)
    (last : readLE s.mem (s.regs 22 + 8) 8 = buf + word n)
    (library : 1 < n → Memmove.Resolved p bias fn s.mem ∧
      Memmove.Runtime p (copyKeep (s.regs 10) n) fn response ∧
      DisjointRead (s.regs 21) 24 (bias + coreRV64MemmoveSlot) 8) :
    ∃ t, ViaElement p response (bias + coreRV64VerifyScriptBase) fn sp buf (s.regs 10) n s t ∧
      CopiedElement r s.regs (bias + coreRV64VerifyScriptBase) sp guard buf n s.mem t := by
  obtain ⟨u, path, site⟩ := dispatchCopy mapped safe read src write aligned input space
    apart source live len pos bound first last ex
  rw [← pc] at path
  refine transferCopy path site (path.mapped mapped ex.2) safe write aligned target top pos
    bound input space apart ex ?_
  intro many
  obtain ⟨⟨stub, exec, slot, resolved, even⟩, runtime, gap⟩ := library many
  refine ⟨⟨path.mapped stub exec.2, exec, slot, ?_, even⟩, runtime⟩
  have bulk := site.2
  rw [ite_eq_right (by omega)] at bulk
  rw [bulk.2.2.2.2.2, StackCopy.prepared_frame _ _ _ _ _ _ gap, resolved]

end BtcLean.Impl.ISA.RV64.Verify
