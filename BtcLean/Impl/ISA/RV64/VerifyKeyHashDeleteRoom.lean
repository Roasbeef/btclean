import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteLengths

/-!
  # The bounds check for the actual pattern

  The external count is too large even at offset zero. The direct
  count is small enough for an unsigned comparison without wrapping.

  Checked claims:
  * The scanner can read candidate bytes exactly when the full pattern fits.
  * A larger pattern goes straight to the script reader without a byte load.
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

/-- The size test takes the comparison branch only if all bytes
of the pattern lie inside the original locking program. -/
theorem deleteRoom
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Remaining r q idx len removed) (pattern : PatternRegs q n)
    (limit : n ≤ 523) :
    CheckedArrives permissions
      ⟨coreRV64FindAndDeleteBase + (if n ≤ 28 then 388 else 240), q, m⟩ (fun t =>
        t.pc = coreRV64FindAndDeleteBase + (if n ≤ 25 - idx then 392 else 282) ∧
        t.regs = q ∧ t.mem = m) := by
  have rest : (word (25 - idx)).toNat = 25 - idx := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have size : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold PatternRegs at pattern
  by_cases inline : n ≤ 28
  · rw [ite_eq_left inline] at pattern ⊢
    rv_window mapped ex
    rw [regs.2.2, pattern.2.1, rest, size]
    refine ⟨_, .refl, ?_, rfl, rfl⟩
    dsimp only
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega
  rw [ite_eq_right inline] at pattern ⊢
  rv_window mapped ex
  rw [regs.2.2, pattern, rest, size, ite_eq_left (by simp; omega), ite_eq_right (by omega)]
  exact ⟨_, .refl, rfl, rfl, rfl⟩

/-- The registers at the byte loop include the full pattern interval,
the original cursor and the unchanged length used when skipping a match. -/
def AtBytes (r : Nat → Word) (idx len removed n : Nat) (s : State) : Prop :=
  s.pc = coreRV64FindAndDeleteBase + 270 ∧ Remaining r s.regs idx len removed ∧
  s.regs 10 = word n ∧ s.regs 11 = pushObject + word n ∧
  s.regs 14 = lockAt idx ∧ s.regs 15 = pushObject ∧
  s.regs 16 = word n ∧ s.regs 17 = word n ∧ s.regs 29 = pushObject + word n

/-- An in-bounds pattern is inline and nonempty. Its first byte
must therefore be compared at the current locking cursor. -/
theorem beginBytes
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Remaining r q idx len removed) (pattern : PatternRegs q n)
    (pos : 0 < n) (room : n ≤ 25 - idx) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 392, q, m⟩ (fun t =>
      AtBytes r idx len removed n t ∧ t.mem = m) := by
  unfold PatternRegs at pattern
  rw [ite_eq_left (by omega)] at pattern
  obtain ⟨width, size, endAt⟩ := pattern
  have pat := regs.1.1.2.2.2.1
  have cur := regs.1.2.1
  have diff := payloadDistinct pushObject pos (by omega)
  rv_window mapped ex
  rv_window mapped ex
  rw [pat, endAt, size, ite_eq_right (by simpa using diff)]
  rv_window mapped ex
  obtain ⟨⟨⟨top, gp, tp, _, obj⟩, _, found, cap, old, stop, op⟩, rem, low⟩ := regs
  exact ⟨_, .refl, ⟨rfl, ⟨⟨⟨top, gp, tp, pat, obj⟩, cur, found, cap, old, stop, op⟩, rem, low⟩,
    rfl, rfl, cur, rfl, width, size, endAt⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
