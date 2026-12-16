import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxAvailable
import BtcLean.Impl.ISA.Core.SecpLaxLength

/-!
  # The two zero-skipping length loops in the RV64 parser

  Checked claims:
  * Each linked zero pass consumes only a checked length byte and advances the source.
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

open Core.SecpParse (shortContent)

/-- A positive bounded byte count stays nonzero as a machine word. -/
theorem nonzero {k : Nat} (pos : 0 < k) (fit : k ≤ 520) : word k ≠ 0 := by
  intro eq
  have val := congrArg BitVec.toNat eq
  simp [word] at val
  omega

/-- Each leading zero advances the checked cursor and drops one length digit. -/
theorem trimStep {upper : Bool} {old : Nat → Word} (image : Linked m)
    (start : Trimming upper r old m n i (k + 1) s)
    (data : Input m n i (0 :: xs)) (fit : k ≤ xs.length) :
    CheckedArrives permissions s (Trimming upper r old m n (i + 1) k) := by
  obtain ⟨mapped, ex⟩ := image
  obtain ⟨pc, live, mem, pos, count⟩ := start
  have bound := data.bound
  have eq := data.whole
  rw [List.length_cons] at eq
  have nz := nonzero (k := k + 1) (by omega) (by omega)
  have sub : word (k + 1) + -1 = word k := by
    rw [← offset]
    exact add_neg_cancel_right _ _
  have b : readLE m (signatureBuffer + word i) 1 = 0 := data.bytes.opcode
  change CheckedArrives permissions ⟨s.pc, s.regs, s.mem⟩ _
  rw [pc, mem]
  cases upper <;> simp only [trimSite, index, Bool.false_eq_true, ite_false, ite_true] at pos ⊢ <;>
    rv_window mapped ex <;> rw [count, ite_eq_right (by simpa using nz)] <;>
    rv_window mapped ex <;> rw [live.1.2.1, pos, b] <;> refine ⟨data.access, ?_⟩ <;>
    rw [ite_eq_right (by decide)] <;> rv_window mapped ex <;> rw [count, sub, pos] <;>
    exact ⟨_, .refl, rfl, ⟨live.1, live.2.1, live.2.2.1, live.2.2.2⟩, rfl, offset i 1, rfl⟩

/-- The linked zero loop stops after exactly the supplied padding,
including the case where the final length is zero. -/
theorem Trimming.strip {upper : Bool} {old : Nat → Word} (image : Linked m)
    (start : Trimming upper r old m n i (k + xs.length) s)
    (data : Input m n i (shortContent xs k ++ ys)) :
    CheckedArrives permissions s (Trimming upper r old m n (i + k) xs.length) := by
  induction k generalizing i s with
  | zero =>
    rw [Nat.zero_add] at start
    exact ⟨_, .refl, start⟩
  | succ k ih =>
    rw [Nat.succ_add] at start
    rw [shortContent, List.replicate_succ, List.cons_append, List.cons_append] at data
    obtain ⟨t, step, next⟩ := trimStep image start data (by simp)
    obtain ⟨u, path, post⟩ := ih (i := i + 1) next data.next
    rw [show i + k.succ = i + 1 + k by omega]
    exact ⟨u, step.trans path, post⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
