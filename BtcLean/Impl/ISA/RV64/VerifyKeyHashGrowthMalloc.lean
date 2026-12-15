import BtcLean.Impl.ISA.RV64.VerifyKeyHashGrowthSave

/-!
  # The first allocation for the signature push

  The prevector is still inline when capacity changes. This selects
  the first allocation case and passes the unsigned capacity in a0.

  Checked claims:
  * The linked code calls malloc with its exact capacity and saved count.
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

variable {cap : Nat}

/-- The allocation request carries the actual capacity as both a size
argument and a saved register, along with the old inline count. -/
def AtMalloc (r : Nat → Word) (m : Memory) (width cap : Nat) (s : State) : Prop :=
  s.pc = coreRV64MallocPLTBase ∧ s.regs 1 = coreRV64PrevectorChangeBase + 112 ∧
  s.regs 10 = word cap ∧ s.regs 9 = word cap ∧ s.regs 18 = word width ∧
  GrowthLive r s.regs ∧ s.mem = m

/-- Narrowing a bounded size to its unsigned low word does not change it. -/
theorem growthLow (bound : cap ≤ 784) : word cap <<< 32 >>> 32 = word cap := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- The inline discriminator selects malloc and passes the full
capacity for the first allocation of this script. -/
theorem callMalloc
    (mapped : Text.Mapped coreRV64PrevectorChangeBase coreRV64PrevectorChange m)
    (ex : TextAccess permissions coreRV64PrevectorChangeBase coreRV64PrevectorChange.size)
    (kept : GrowthLive r q) (capacity : q 11 = word cap)
    (threshold : q 15 = 28) (count : q 18 = word width) (few : width ≤ 3)
    (bound : cap ≤ 784) :
    CheckedArrives permissions ⟨coreRV64PrevectorChangeBase + 74, q, m⟩
      (AtMalloc r m width cap) := by
  rv_window mapped ex
  have size : (word width).toNat = width := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [threshold, count, size, capacity, growthLow bound]
  have small : (28 : Word).toNat = 28 := rfl
  rw [small, ite_eq_left (by simp; omega)]
  rv_window mapped ex
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, count, ⟨kept.1, kept.2.1, kept.2.2.1, ?_⟩, rfl⟩
  intro j hj
  have high := kept.2.2.2 j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right, high]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
