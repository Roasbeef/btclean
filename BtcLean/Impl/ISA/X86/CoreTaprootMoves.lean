import BtcLean.Impl.ISA.Core.ObjectMove
import BtcLean.Impl.ISA.X86.CheckSigHashFrame
import BtcLean.Impl.ISA.X86.HasherRoutine

/-!
  # What an outer caller holds at a later point on x86-64

  The outermost caller owns the checker, the transaction, the prepared
  hashes and the global data. VerifyScript and its callees change only
  their stack and new storage, so these objects are the same at each
  signature check.

  Checked claims:
  * `Caller.later`: every range of the caller is one at the later point, with
    the same bytes.
  * `moves`: every range of the caller has its bytes at the later point and
    lies outside each block of the shared stack.
  * `codeLater`: linked code is intact at the later point.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open CheckSig (Held)
open Hasher (user)

/-- A readable range that the outermost caller has in use outside the shared
stack `S`. -/
abbrev Caller (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory) (a : Word)
    (n : Nat) : Prop :=
  StackBlock.Foreign (Held p H base) (0#64, S.2) S.1 a n

variable {p : Permissions} {H : Heap (Data p)} {S T z : Word × Nat} {base m : Memory} {sp a : Word}
  {mine : List (Word × Nat)} {k n : Nat} {code : Array (BitVec 8)}

/-- A caller range is apart from the shared stack. -/
theorem Caller.apart (own : Caller p H S base a n) : Apart S (a, n) := by
  have := Apart.of_reads (r := (a, n)) own.2
  rwa [BitVec.add_zero] at this

/-- What an outer caller owns is unchanged at a later point. -/
theorem Caller.later (work : HeapWork H S base m mine k) (part : Part T S) :
    Core.Moves (Held p H base) (0#64, S.2) S.1 base (Held p H m) (0#64, T.2) T.1 m := by
  refine ⟨fun a n own => ⟨⟨own.1.1, fun i lt => ⟨(own.1.2 i lt).1, work.old (own.1.2 i lt).2⟩⟩, ?_⟩,
    fun a own => ?_⟩
  · have := ((Caller.apart own).mono part).reads
    change StackBlock.Away (0#64, T.2) T.1 a n
    unfold StackBlock.Away
    rwa [BitVec.add_zero]
  · have taken : H.Owned base a 1 := fun i lt => (own.1.2 i lt).2
    simpa using work.keeps.byte taken (Clear.single (Caller.apart own).reads) (Nat.lt_succ_self 0)

/-- The caller owns such a range. -/
theorem Caller.owned (h : Caller p H S base a n) : H.Owned base a n := fun i lt => (h.1.2 i lt).2

/-- Every caller range has its bytes at a later point and lies outside each
block on the shared stack. -/
theorem moves (work : HeapWork H S base m mine k) (part : Part (sp + z.1, z.2) S) :
    Core.Moves (Held p H base) (0#64, S.2) S.1 base (user p) z sp m :=
  ⟨fun _ _ own => ⟨⟨own.1.1, fun i lt => (own.1.2 i lt).1⟩,
      ((Caller.apart own).mono part).reads⟩, fun a own => by
    have taken : H.Owned base a 1 := fun i lt => (own.1.2 i lt).2
    simpa using work.keeps.byte taken (Clear.single (Caller.apart own).reads) (Nat.lt_succ_self 0)⟩

/-- Linked code is intact at a later point. -/
theorem codeLater (write : UserSpan p.writable S.1 S.2) (work : HeapWork H S base m mine k)
    (h : Mapped a code base ∧ UserSpan p.executable a code.size) :
    Mapped a code m ∧ UserSpan p.executable a code.size :=
  ⟨work.keeps.mapped (fun i lt => by
    by_contra free
    exact p.protectedCode _ (h.2.2 i lt).2 (H.usable _ _ free).2.2)
    (Clear.single (write.apart h.2)) h.1, h.2⟩

end BtcLean.Impl.ISA.X86.CoreTaproot
