import BtcLean.Impl.ISA.Core.ObjectMove
import BtcLean.Impl.ISA.RV64.CoreHeldRange
import BtcLean.Impl.ISA.RV64.CoreSession

/-!
  # What an outer caller holds at a later point on RV64

  The outermost caller owns the checker, the transaction, the prepared
  hashes and the global data. VerifyScript and its callees change only
  their stack and new storage, so these objects are the same at each
  signature check.

  Checked claims:
  * `moves`: every range of the caller has its bytes at the later point and
    lies outside each block of the shared stack.
  * `codeLater`: linked code is intact at the later point.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open CoreSpend (Data Held HeldRange writeApart)

variable {p : Permissions} {H : Heap (Data p)} {S z : Word × Nat} {base m : Memory} {sp a : Word}
  {mine : List (Word × Nat)} {k n : Nat} {code : Array (BitVec 8)}

/-- A caller range is apart from the shared stack. -/
theorem HeldRange.apart (own : HeldRange p H S base a n) : Apart S (a, n) := by
  have := Apart.of_reads (r := (a, n)) own.2
  rwa [BitVec.add_zero] at this

/-- Every caller range has its bytes at a later point and lies outside each
block on the shared stack. -/
theorem moves (work : HeapWork H S base m mine k) (part : Part (sp + z.1, z.2) S) :
    Core.Moves (Held p H base) (0#64, S.2) S.1 base p.readable z sp m :=
  ⟨fun _ _ own => ⟨⟨own.1.1, fun i lt => (own.1.2 i lt).1⟩,
      ((HeldRange.apart own).mono part).reads⟩, fun a own => by
    have taken : H.Owned base a 1 := fun i lt => (own.1.2 i lt).2
    simpa using work.keeps.byte taken (Clear.single (HeldRange.apart own).reads)
      (Nat.lt_succ_self 0)⟩

/-- Linked code is intact at a later point. -/
theorem codeLater (write : Span p.writable S.1 S.2) (work : HeapWork H S base m mine k)
    (h : Mapped a code base ∧ TextAccess p a code.size) :
    Mapped a code m ∧ TextAccess p a code.size :=
  ⟨work.keeps.mapped (fun i lt => by
    by_contra free
    exact p.protectedCode _ (h.2.2.2 i lt) (H.usable _ _ free).2)
    (fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact writeApart write h.2.2) h.1, h.2⟩

end BtcLean.Impl.ISA.RV64.CoreTaproot
