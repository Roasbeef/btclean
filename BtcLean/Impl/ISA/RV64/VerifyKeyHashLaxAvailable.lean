import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxByte

/-!
  # Bounding the RV64 extended length digits

  Checked claims:
  * The checked suffix bound covers the entire field before the first digit read.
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

/-- At this site x14 gives the number of unprocessed length digits. -/
def trimSite (upper : Bool) : Word := coreRV64ParseDerLaxBase + if upper then 488 else 426

/-- Both readers test for an exhausted length before dereferencing the
next digit. The cursor still refers to the original source. -/
def Trimming (upper : Bool) (r old : Nat → Word) (m : Memory) (n i k : Nat) (s : State) : Prop :=
  s.pc = trimSite upper ∧ Live upper r old n s.regs ∧ s.mem = m ∧
    s.regs (index upper) = word i ∧ s.regs 14 = word k

/-- A short buffer cannot supply an extended length. The subtraction
uses the full original cursor and strips only the high bit of the tag. -/
theorem available {upper : Bool} {old : Nat → Word} (image : Linked m)
    (live : Live upper r old n q) (pos : q (index upper) = word i)
    (data : Input m n i xs) (loaded : q 14 = word tag.toNat) (long : 128 ≤ tag.toNat) :
    CheckedArrives permissions ⟨longSite upper, q, m⟩
      (if tag.toNat - 128 ≤ xs.length
       then Trimming upper r old m n i (tag.toNat - 128) else Failed r m) := by
  obtain ⟨mapped, ex⟩ := image
  have lt := data.bound
  have eq := data.whole
  have bound := tag.toNat_lt
  have sub : word n - word i = word xs.length :=
    (Tokenizer.word_sub (by omega)).trans (congrArg word (by omega))
  have count : word tag.toNat + -128 = word (tag.toNat - 128) := by
    change word tag.toNat + -word 128 = _
    rw [← BitVec.sub_eq_add_neg, Tokenizer.word_sub long]
  cases upper <;>
    simp only [longSite, index, Bool.false_eq_true, ite_false, ite_true] at pos ⊢ <;>
    rv_window mapped ex <;> rw [pos, live.2.1, loaded, count, sub] <;>
    by_cases fit : tag.toNat - 128 ≤ xs.length
  all_goals
    first
    | rw [ite_eq_left fit, ite_eq_right (by simp [word]; omega)]
      exact ⟨_, .refl, rfl, ⟨live.1, live.2.1, live.2.2.1, live.2.2.2⟩, rfl, pos, rfl⟩
    | rw [ite_eq_right fit, ite_eq_left (by simp [word]; omega)]
      exact ⟨_, .refl, rfl, live.1.1, live.2.2.1, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
