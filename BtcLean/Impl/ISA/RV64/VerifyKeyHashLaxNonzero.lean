import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxBound

/-!
  # The first significant RV64 INTEGER length digit

  Checked claims:
  * A fourth significant length byte selects failure before either length accumulation loop.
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

/-- Each accepted length still points to its first significant byte.
The count is the remainder after stripping exactly the leading zeros. -/
def Significant (upper : Bool) (r old : Nat → Word) (m : Memory) (n i k : Nat) (s : State) :
    Prop :=
  s.pc = coreRV64ParseDerLaxBase + (if upper then 578 else 452) ∧
    Live upper r old n s.regs ∧ s.mem = m ∧ s.regs (index upper) = word i ∧
    s.regs 14 = word k ∧ s.regs 13 = signatureBuffer + word i

/-- A first significant digit makes the code test the remaining width
against three before it starts accumulating the length. -/
theorem nonzeroDigit {upper : Bool} {old : Nat → Word} (image : Linked m)
    (start : Trimming upper r old m n i k s) (data : Input m n i (tag :: xs))
    (pos : 0 < k) (fit : k ≤ 520) (nz : tag ≠ 0) :
    CheckedArrives permissions s
      (if k < 4 then Significant upper r old m n i k else Failed r m) := by
  obtain ⟨mapped, ex⟩ := image
  obtain ⟨pc, live, mem, src, count⟩ := start
  have nzWord : word tag.toNat ≠ 0 := by
    have h := tag.toNat_lt
    exact nonzero (by
      by_contra! le
      exact nz (UInt8.toNat_inj.mp (by change tag.toNat = 0; omega))) (by omega)
  change CheckedArrives permissions ⟨s.pc, s.regs, s.mem⟩ _
  rw [pc, mem]
  cases upper <;>
    simp only [trimSite, index, Bool.false_eq_true, ite_false, ite_true] at src ⊢ <;>
    rv_window mapped ex <;> rw [count, ite_eq_right (by simpa using nonzero pos fit)] <;>
    rv_window mapped ex <;> rw [live.1.2.1, src, data.bytes.opcode] <;>
    refine ⟨data.access, ?_⟩ <;> rw [ite_eq_left (bne_iff_ne.mpr nzWord)] <;>
    rv_window mapped ex <;> rw [count] <;> by_cases ok : k < 4
  all_goals
    first
    | rw [ite_eq_left ok, ite_eq_right (by simp [word]; omega)]
      exact ⟨_, .refl, rfl, ⟨live.1, live.2.1, rfl, live.2.2.2⟩, rfl, src, count, rfl⟩
    | rw [ite_eq_right ok, ite_eq_left (by simp [word]; omega)]
      exact ⟨_, .refl, rfl, live.1.1, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
