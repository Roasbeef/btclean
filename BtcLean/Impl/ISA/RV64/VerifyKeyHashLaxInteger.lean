import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxLength

/-!
  # Both linked RV64 INTEGER readers

  Checked claims:
  * Each reaches the measured payload and trailing bytes, or the actual failure epilogue.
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

variable {upper : Bool} {old : Nat → Word}

/-- A successful read retains the full payload in the input with its trailing bytes. -/
def Read (upper : Bool) (r old : Nat → Word) (m : Memory) (n : Nat)
    (result : Option (List UInt8 × List UInt8)) (s : State) : Prop :=
  match result with
  | none => Failed r m s
  | some (payload, tail) =>
    ∃ i, Input m n i (payload ++ tail) ∧ Field upper r old m n i payload.length s

/-- Splitting the measured suffix at its length gives exactly the payload
and the independent reader's remaining bytes. -/
theorem Sized.read {result : Option (Nat × List UInt8)}
    (h : Sized upper r old m n result s) :
    Read upper r old m n
      (match (generalizing := false) result with
       | some (k, tail) =>
         if k ≤ tail.length then some (tail.take k, tail.drop k) else none
       | none => none) s := by
  cases result with
  | none => exact h
  | some pair =>
    obtain ⟨k, tail⟩ := pair
    rw [Sized] at h
    dsimp only
    by_cases fit : k ≤ tail.length
    · rw [ite_eq_left fit] at h ⊢
      obtain ⟨i, data, field⟩ := h
      rw [Read, List.take_append_drop, List.length_take, Nat.min_eq_left fit]
      exact ⟨i, data, field⟩
    rw [ite_eq_right fit] at h ⊢
    exact h

/-- From either tag test, every possible suffix has the same outcome
as the independent INTEGER reader, including incomplete and overlong fields. -/
theorem integer (image : Linked m) (live : Live upper r old n q)
    (pos : q (index upper) = word i) (data : Input m n i xs) :
    CheckedArrives permissions ⟨tagSite upper, q, m⟩
      (Read upper r old m n (Der.readInteger xs)) := by
  cases xs with
  | nil => exact emptyTag image live pos data
  | cons b tail =>
    obtain ⟨t, path, test⟩ := testTag image live pos data
    rw [Der.readInteger]
    by_cases ok : b = 2
    · rw [ite_eq_left ok] at test ⊢
      obtain ⟨u, steps, read⟩ := test.read image data.next
      exact ⟨u, path.trans steps, read.read⟩
    rw [ite_eq_right ok] at test ⊢
    exact ⟨t, path, test⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
