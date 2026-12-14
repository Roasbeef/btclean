import BtcLean.Impl.ISA.RV64.VerifyKeyHashHeaderMedium

/-!
  # The RV64 PUSHDATA2 end iterator

  This path appends two length bytes with a single shift. Both the
  source and destination fall in the inline prevector.

  Checked claims:
  * The length survives the linked sixteen-bit truncation.
  * The real shift call uses the old end, its successor by two and count zero.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

variable {n : Nat} {q : Nat → Word}

/-- Shifting a legal element length left and back in RV64 preserves all
its bits, even in the sixteen-bit PUSHDATA2 path. -/
theorem wideLength (bound : n ≤ 520) : word n <<< 48 >>> 48 = word n := by
  apply BitVec.eq_of_toNat_eq
  have fits : n < 2 ^ 64 := by omega
  simp only [word, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt fits, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- The PUSHDATA2 branch recomputes the length, keeps the full and
low sixteen bits and passes the two end iterators with zero count. -/
theorem wideMove
    (mapped : Text.Mapped coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript m)
    (ex : TextAccess permissions coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript.size)
    (held : BuildLive r array q) (one : readLE m (pushObject + 28) 4 = 1)
    (vector : SignatureHeader m array ptr n) (bound : n ≤ 520) :
    CheckedArrives permissions ⟨coreRV64BuildSignatureScriptBase + 380, q, m⟩ (fun t =>
      t.pc = coreRV64MemmovePLTBase ∧ t.regs 1 = coreRV64BuildSignatureScriptBase + 440 ∧
      BuildLive r array t.regs ∧ t.regs 9 = pushObject + 1 ∧ t.regs 19 = word n ∧
      t.regs 20 = word n ∧ t.regs 10 = pushObject + 3 ∧ t.regs 11 = pushObject + 1 ∧
      t.regs 12 = 0 ∧ t.mem = m) := by
  obtain ⟨top, src, dst, guard, high⟩ := held
  obtain ⟨first, last, start, stop⟩ := vector
  change q 18 = pushObject at dst
  rv_window mapped ex
  rw [dst, src, first, one]
  erw [last]
  refine ⟨start, stop, access (by decide), ?_⟩
  rw [BitVec.add_comm ptr, BitVec.add_sub_cancel, ite_eq_right (by decide)]
  rv_window mapped ex
  rv_window mapped ex
  rw [dst, wideLength bound]
  refine ⟨_, .refl, rfl, rfl, ⟨top, src, dst, guard, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro j hj
  have same := high j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> exact same

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
