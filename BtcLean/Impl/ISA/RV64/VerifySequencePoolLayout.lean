import BtcLean.Impl.ISA.Core.SequencePoolSpace
import BtcLean.Impl.ISA.RV64.VerifySequencePoolImages

/-!
  # RV64 Core permissions for the sequence pools

  The client may write its stack and status and use the heap intervals.
  The private allocator index lives outside the guest permissions.
  These are finite virtual intervals in the byte memory model. No
  host allocation, compiler provenance or C++ object lifetime theorem
  is required or claimed.

  Checked claims:
  * Both data permissions cover the common heap.
  * All accessible data lie in ordinary user RAM.
  * The protected data of the original two-push entry fit below the heap.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequencePool

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core

open SequencePool

/-- Keep the low stack, status and images separate from the heap.
The interval above the interrupt controller includes the general
reader fallback. The legacy transaction has a separate read-only region. -/
def permissions : Permissions where
  executable x := 0x60000 ≤ x.toNat ∧ x.toNat < 0x900000 ∧
    ∃ a code, Images a code ∧ a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + code.size
  readable x := x.toNat < 0x1000000 ∨ 0x4000000 ≤ x.toNat ∧ x.toNat < 0x90000000 ∨
    0x2400000 ≤ x.toNat ∧ x.toNat < 0x3500000
  writable x := (0x4000 ≤ x.toNat ∧ x.toNat < 0x4004) ∨
    (0x7000 ≤ x.toNat ∧ x.toNat < 0x8000) ∨ (0x4000000 ≤ x.toNat ∧ x.toNat < 0x90000000)
  protectedCode := by intro x text write; omega

/-- The permitted bytes lie below 56 bits and avoid the interrupt controller. -/
theorem ordinary (x : Word) (access : permissions.readable x ∨ permissions.writable x) :
    x.toNat < 2 ^ 56 ∧ (x.toNat < 33554432 ∨ 34340864 ≤ x.toNat) := by
  simp only [permissions] at access
  omega

/-- The original two-push fixture protects only lower addresses. -/
theorem low : Low VerifyPairExample.live := by
  intro x held
  unfold VerifyPairExample.live at held
  omega

/-- The two guest data permissions cover every common pool allocation. -/
theorem access : Access permissions.readable permissions.writable :=
  fun _ lo hi => ⟨.inr (.inl ⟨lo, hi⟩), .inr (.inr ⟨lo, hi⟩)⟩

end BtcLean.Impl.ISA.RV64.VerifySequencePool
