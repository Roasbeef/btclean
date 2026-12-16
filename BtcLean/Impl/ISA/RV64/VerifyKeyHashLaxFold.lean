import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxDigit

/-!
  # Reading every significant length digit on RV64

  Checked claims:
  * The complete checked loop computes the big-endian value at the payload bound test.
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

variable {upper : Bool} {old : Nat → Word} {acc : Nat}

/-- At the last digit, both code paths jump back to their payload test. -/
theorem Step.done (h : Step upper r old m n k k acc s) (image : Linked m) :
    CheckedArrives permissions s (Measured upper r old m n k acc) := by
  obtain ⟨mapped, ex⟩ := image
  obtain ⟨pc, live, mem, pos, count, _⟩ := h
  change CheckedArrives permissions ⟨s.pc, s.regs, s.mem⟩ _
  rw [pc, mem, ite_eq_left (by rfl)]
  cases upper <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    rv_window mapped ex <;>
    exact ⟨_, .refl, rfl, ⟨live.1, live.2.1, live.2.2.1, live.2.2.2⟩, rfl, pos, count⟩

/-- At a strict prefix the next load uses the advanced source. -/
theorem Step.more (h : Step upper r old m n i k acc s) (ne : i ≠ k) :
    Digits upper r old m n i k acc s :=
  ⟨h.1.trans (ite_eq_right ne), h.2⟩

/-- The length loop reads the significant digits in order and stops
before any subsequent payload or trailing byte. -/
theorem fold (image : Linked m) (start : Digits upper r old m n i k acc s)
    (data : Input m n i ((tag :: xs) ++ ys)) (endPos : i + (tag :: xs).length = k) :
    CheckedArrives permissions s
      (Measured upper r old m n k
        ((tag :: xs).foldl (fun a b => a * 256 + b.toNat) acc)) := by
  have fits : k ≤ n := by rw [← data.whole, List.length_append]; omega
  induction xs generalizing i tag s acc with
  | nil =>
    obtain ⟨u, path, post⟩ := digit image start data fits
    have last : i + 1 = k := endPos
    rw [last] at post
    obtain ⟨v, back, ok⟩ := post.done image
    exact ⟨v, path.trans back, ok⟩
  | cons b tail ih =>
    obtain ⟨u, path, post⟩ := digit image start data fits
    simp only [List.length_cons] at endPos
    obtain ⟨v, back, ok⟩ := ih (tag := b) (post.more (by omega)) data.next (by simp; omega)
    exact ⟨v, path.trans back, ok⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
