import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxNonzero

/-!
  # Length accumulators in the RV64 lax reader

  Checked claims:
  * Both loops initialize a zero accumulator and use the first payload byte as their bound.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

/-- Each reader has a separate big-endian accumulator loop. -/
def digitSite (upper : Bool) : Word := coreRV64ParseDerLaxBase + if upper then 586 else 460

/-- The accumulated length covers the bytes already consumed. The source
and end registers delimit exactly the outstanding length bytes. -/
def Digits (upper : Bool) (r old : Nat → Word) (m : Memory) (n i stop acc : Nat)
    (s : State) : Prop :=
  s.pc = digitSite upper ∧ Live upper r old n s.regs ∧ s.mem = m ∧
    s.regs (index upper) = word stop ∧ s.regs (width upper) = word acc ∧
    s.regs 13 = signatureBuffer + word i ∧ s.regs 11 = signatureBuffer + word stop

/-- The start of either loop adds the digit count to the source offset,
saves the corresponding pointer and starts the fold at zero. -/
theorem beginDigits {upper : Bool} {old : Nat → Word} (image : Linked m)
    (start : Significant upper r old m n i k s) :
    CheckedArrives permissions s (Digits upper r old m n i (i + k) 0) := by
  obtain ⟨mapped, ex⟩ := image
  obtain ⟨pc, live, mem, pos, count, src⟩ := start
  change CheckedArrives permissions ⟨s.pc, s.regs, s.mem⟩ _
  rw [pc, mem]
  cases upper <;> simp only [index, Bool.false_eq_true, ite_false, ite_true] at pos ⊢
  · rv_block mapped 460
    rw [pos, count, offset i k, live.1.2.1]
    exact ⟨_, .refl, rfl, ⟨live.1, live.2.1, live.2.2.1, trivial⟩, rfl, rfl, rfl, src, rfl⟩
  rv_block mapped 586
  rw [pos, count, offset i k, live.1.2.1]
  exact ⟨_, .refl, rfl, ⟨live.1, live.2.1, live.2.2.1, live.2.2.2⟩, rfl, rfl, rfl, src, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
