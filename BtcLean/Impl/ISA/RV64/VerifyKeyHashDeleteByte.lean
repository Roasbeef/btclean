import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteRoom

/-!
  # The byte test in RV64 signature deletion

  Each iteration loads one pattern byte and one candidate byte. An
  unequal pair reaches the reader immediately without another load.

  Checked claims:
  * The encoded comparison tests exact byte equality.
  * Only a matching pair advances the two pointers toward the end.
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

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}

variable {a c : UInt8}

/-- Zero-extending a byte to the machine word preserves and reflects
equality of the two bytes. -/
theorem byteWord_eq : word a.toNat = word c.toNat ↔ a = c := by
  have small (x : UInt8) : x.toNat < 2 ^ 64 :=
    Nat.lt_trans x.toBitVec.isLt (by decide : 2 ^ 8 < 2 ^ 64)
  rw [← BitVec.toNat_inj, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (small a),
    Nat.mod_eq_of_lt (small c),
    UInt8.toNat_inj]

/-- Comparing the two addressed bytes advances to the increment
exactly on equality, changing neither memory nor the two cursors. -/
theorem deleteByte
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (left : DataAccess permissions.readable (q 15) 1)
    (right : DataAccess permissions.readable (q 14) 1)
    (first : readLE m (q 15) 1 = word a.toNat)
    (second : readLE m (q 14) 1 = word c.toNat) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 270, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + (if a = c then 262 else 282) ∧ t.mem = m ∧
      ∀ j, j ∉ [12, 13] → t.regs j = q j) := by
  rv_window mapped ex
  rw [first, second]
  refine ⟨left, right, _, .refl, ?_, rfl, ?_⟩
  · dsimp only
    simp only [beq_iff_eq, byteWord_eq]
    split <;> rfl
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

/-- After a matching byte the loop increments both cursors and
branches on whether the new pattern cursor equals its end. -/
theorem advanceByte
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 262, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + (if q 11 = q 15 + 1 then 370 else 270) ∧
      t.mem = m ∧ t.regs 15 = q 15 + 1 ∧ t.regs 14 = q 14 + 1 ∧
      ∀ j, j ∉ [14, 15] → t.regs j = q j) := by
  rv_window mapped ex
  refine ⟨_, .refl, ?_, rfl, rfl, rfl, ?_⟩
  · dsimp only
    simp only [beq_iff_eq]
    split <;> rfl
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
