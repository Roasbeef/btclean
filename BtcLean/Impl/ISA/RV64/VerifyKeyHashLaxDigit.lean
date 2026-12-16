import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxDigits

/-!
  # The RV64 big-endian length update

  Checked claims:
  * Each byte advances the source, shifts the accumulator by eight and adds that byte.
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

/-- The exact low word of one big-endian fold step is computed by SLLI and ADD. -/
theorem shift (a b : Nat) : (word a <<< 8) + word b = word (a * 256 + b) := by
  rw [← offset, word, word, word, BitVec.ofNat_mul]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq]

/-- The two loop branches retire the length accumulation on the exact last digit. -/
def Step (upper : Bool) (r old : Nat → Word) (m : Memory) (n i stop acc : Nat)
    (s : State) : Prop :=
  s.pc = (if i = stop then coreRV64ParseDerLaxBase + (if upper then 600 else 474)
    else digitSite upper) ∧ Live upper r old n s.regs ∧ s.mem = m ∧
    s.regs (index upper) = word stop ∧ s.regs (width upper) = word acc ∧
    s.regs 13 = signatureBuffer + word i ∧ s.regs 11 = signatureBuffer + word stop

/-- One checked load in either loop matches the corresponding arithmetic
step, using the actual end pointer for the continuation test. -/
theorem digit {upper : Bool} {old : Nat → Word} {acc : Nat} (image : Linked m)
    (start : Digits upper r old m n i k acc s) (data : Input m n i (tag :: xs)) (fit : k ≤ n) :
    CheckedArrives permissions s (Step upper r old m n (i + 1) k (acc * 256 + tag.toNat)) := by
  obtain ⟨mapped, ex⟩ := image
  obtain ⟨pc, live, mem, pos, count, src, stop⟩ := start
  have bound := data.bound
  have eq := data.whole
  rw [List.length_cons] at eq
  have next : signatureBuffer + word i + 1 = signatureBuffer + word (i + 1) := by
    rw [BitVec.add_assoc]
    exact congrArg _ (offset i 1)
  have ne (diff : i + 1 ≠ k) :
      signatureBuffer + word (i + 1) ≠ signatureBuffer + word k := by
    intro same
    have e := congrArg BitVec.toNat (add_left_cancel same)
    simp [word] at e
    omega
  change CheckedArrives permissions ⟨s.pc, s.regs, s.mem⟩ _
  rw [pc, mem]
  cases upper <;>
    simp only [digitSite, width, Bool.false_eq_true, ite_false, ite_true] at count ⊢ <;>
    rv_window mapped ex <;> rw [src, stop, count, data.bytes.opcode, shift, next] <;>
    refine ⟨data.access, _, .refl, ?_, ⟨live.1, live.2.1, live.2.2.1, live.2.2.2⟩, rfl,
      pos, rfl, rfl, stop⟩ <;> by_cases last : i + 1 = k
  all_goals
    first
    | subst k; simp
    | rw [ite_eq_left (bne_iff_ne.mpr (ne last)), ite_eq_right last]; rfl
    | rw [ite_eq_left (bne_iff_ne.mpr (ne last).symm), ite_eq_right last]; rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
