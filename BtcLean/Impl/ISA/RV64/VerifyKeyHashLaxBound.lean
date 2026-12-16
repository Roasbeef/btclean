import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxMeasured

/-!
  # Lax INTEGER payload bounds on RV64

  Checked claims:
  * No accepted payload extends past the measured operand, even with trailing bytes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 2048

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

/-- Both linked payload checks compare the decoded length with the remainder.
For the first field the next position is the payload start plus its length. -/
theorem bound {upper : Bool} {old : Nat → Word} (image : Linked m)
    (state : Measured upper r old m n i k s) (small : k < 2 ^ 24)
    (data : Input m n i xs) :
    CheckedArrives permissions s
      (if k ≤ xs.length then Field upper r old m n i k else Failed r m) := by
  obtain ⟨mapped, ex⟩ := image
  obtain ⟨pc, live, mem, pos, count⟩ := state
  have lt := data.bound
  have whole := data.whole
  have sub : word n - word i = word xs.length :=
    (Tokenizer.word_sub (by omega)).trans (congrArg word (by omega))
  change CheckedArrives permissions ⟨s.pc, s.regs, s.mem⟩ _
  rw [pc, mem]
  cases upper <;>
    simp only [boundSite, index, width, Bool.false_eq_true, ite_false, ite_true] at pos count ⊢ <;>
    rv_window mapped ex <;> rw [live.2.1, pos, sub, count] <;>
    by_cases fit : k ≤ xs.length
  · rw [ite_eq_left fit, ite_eq_right (by simp [word]; omega)]
    refine ⟨_, .single (checked_of_decodeAt (off := 218) (op := .add 22 12 15) (n := 4)
      mapped ex.2 (by decide) (by decide +kernel) trivial),
      live.1, rfl, rfl, pos, count, rfl, live.2.1, ?_⟩
    change s.regs 12 + s.regs 15 = _
    rw [pos, count, BitVec.add_comm, offset]
  · rw [ite_eq_right fit, ite_eq_left (by simp [word]; omega)]
    exact ⟨_, .refl, rfl, live.1.1, rfl, rfl⟩
  · rw [ite_eq_left fit, ite_eq_left (by simp [word]; omega)]
    exact ⟨_, .refl, live.1, rfl, rfl, pos, count, rfl, live.2.2.2⟩
  rw [ite_eq_right fit, ite_eq_right (by simp [word]; omega)]
  rv_window mapped ex
  exact ⟨_, .refl, rfl, live.1.1, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
