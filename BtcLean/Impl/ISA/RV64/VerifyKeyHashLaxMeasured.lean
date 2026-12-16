import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxTrim

/-!
  # Measured RV64 INTEGER payloads

  Checked claims:
  * A length exhausting the digit counter directly enters the zero-width payload path.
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

/-- At the payload test, both the original input and the decoded size are still live. -/
def Measured (upper : Bool) (r old : Nat → Word) (m : Memory) (n i k : Nat) (s : State) : Prop :=
  s.pc = boundSite upper ∧ Live upper r old n s.regs ∧ s.mem = m ∧
    s.regs (index upper) = word i ∧ s.regs (width upper) = word k

/-- Both validated length paths retain the payload start and size.
Only the first path also needs the total and the next INTEGER position. -/
def Field (upper : Bool) (r old : Nat → Word) (m : Memory) (n i k : Nat) (s : State) : Prop :=
  PairHeld r s.regs ∧ s.mem = m ∧ s.regs 10 = 0 ∧ s.regs (index upper) = word i ∧
    s.regs (width upper) = word k ∧
    if upper then s.pc = coreRV64ParseDerLaxBase + 294 ∧
      s.regs 15 = old 15 ∧ s.regs 12 = old 12
    else s.pc = tagSite true ∧ s.regs 8 = word n ∧ s.regs 22 = word (i + k)

/-- The end of a digit loop without significant digits directly sets
a zero length, even if no byte remains after the field. -/
theorem noDigits {upper : Bool} {old : Nat → Word} (image : Linked m)
    (start : Trimming upper r old m n i 0 s) :
    CheckedArrives permissions s (Field upper r old m n i 0) := by
  obtain ⟨mapped, ex⟩ := image
  obtain ⟨pc, live, mem, pos, count⟩ := start
  change CheckedArrives permissions ⟨s.pc, s.regs, s.mem⟩ _
  rw [pc, mem]
  cases upper <;>
    simp only [trimSite, index, Bool.false_eq_true, ite_false, ite_true] at pos ⊢ <;>
    rv_window mapped ex <;> rw [count, ite_eq_left (by decide)] <;>
    rv_window mapped ex
  · exact ⟨_, .refl, live.1, rfl, live.2.2.1, pos, rfl, rfl, live.2.1, pos⟩
  exact ⟨_, .refl, live.1, rfl, live.2.2.1, pos, rfl, rfl, live.2.2.2⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
