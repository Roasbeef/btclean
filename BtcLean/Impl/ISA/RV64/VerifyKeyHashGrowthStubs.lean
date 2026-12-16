import BtcLean.Impl.ISA.RV64.VerifyKeyHashGrowthRequest

/-!
  # The RV64 signature growth library calls

  Core uses different stubs for the allocation and for the copy of the
  existing header. Both load an installed pointer from the pinned slot.

  Checked claims:
  * The helper reaches malloc and memcpy without losing any call argument.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

/-- The library entry is reached with all registers intact except the
architectural link and target scratch registers used by the PLT. -/
def AtGrowthStub (target : Word) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = target ∧ t.mem = m ∧ ∀ j, j ≠ 6 → j ≠ 28 → t.regs j = r j

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked malloc stub loads its own resolved slot and jumps
to the service with all call arguments intact. -/
theorem ImageAt.malloc (h : ImageAt hash m) (size : hash.length = 20)
    (r : Nat → Word) :
    CheckedArrives permissions ⟨coreRV64MallocPLTBase, r, m⟩
      (AtGrowthStub 0x5500 r m) := by
  have code := h.mapped size (imageIndex coreRV64MallocPLTBase) rfl (by decide)
  have ex := executable .malloc (by decide)
  have slot : readLE m coreRV64MallocSlot 8 = 0x5500 := h.field size rfl (by decide)
  rw [← BitVec.add_zero coreRV64MallocPLTBase]
  rv_window code ex
  refine ⟨access (by decide), ?_⟩
  erw [slot]
  refine ⟨_, .refl, rfl, rfl, ?_⟩
  intro j a b
  simp [put_apply, a, b]

/-- The linked memcpy stub loads its own resolved slot and jumps
to the service with all call arguments intact. -/
theorem ImageAt.memcpy (h : ImageAt hash m) (size : hash.length = 20)
    (r : Nat → Word) :
    CheckedArrives permissions ⟨coreRV64MemcpyPLTBase, r, m⟩
      (AtGrowthStub 0x5700 r m) := by
  have code := h.mapped size (imageIndex coreRV64MemcpyPLTBase) rfl (by decide)
  have ex := executable .memcpy (by decide)
  have slot : readLE m coreRV64MemcpySlot 8 = 0x5700 := h.field size rfl (by decide)
  rw [← BitVec.add_zero coreRV64MemcpyPLTBase]
  rv_window code ex
  refine ⟨access (by decide), ?_⟩
  erw [slot]
  refine ⟨_, .refl, rfl, rfl, ?_⟩
  intro j a b
  simp [put_apply, a, b]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
