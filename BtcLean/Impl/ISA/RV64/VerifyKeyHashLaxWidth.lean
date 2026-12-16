import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxFold

/-!
  # Exact RV64 lengths or a checked failure

  Checked claims:
  * Both big-endian readers bound the decoded payload and reject excess digits.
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

/-- The actual parser tests the payload bound immediately after reading its length. -/
def Sized (upper : Bool) (r old : Nat → Word) (m : Memory) (n : Nat)
    (result : Option (Nat × List UInt8)) (s : State) : Prop :=
  match result with
  | none => Failed r m s
  | some (k, xs) =>
    if k ≤ xs.length then ∃ i, Input m n i xs ∧ Field upper r old m n i k s else Failed r m s

/-- Measuring the length and testing it against the reached remainder
decides exactly whether the entire specified slice fits. -/
theorem Measured.check (start : Measured upper r old m n i k s) (image : Linked m)
    (small : k < 2 ^ 24) (data : Input m n i xs) :
    CheckedArrives permissions s (Sized upper r old m n (some (k, xs))) := by
  obtain ⟨t, path, post⟩ := bound image start small data
  refine ⟨t, path, ?_⟩
  rw [Sized]
  by_cases fit : k ≤ xs.length
  · rw [ite_eq_left fit] at post ⊢
    exact ⟨i, data, post⟩
  rw [ite_eq_right fit] at post ⊢
  exact post

/-- The measured nonzero suffix of a length field may contain at most
three bytes. The empty suffix denotes zero without a further read. -/
theorem significant (image : Linked m) (start : Trimming upper r old m n i xs.length s)
    (data : Input m n i (xs ++ ys)) (head : xs.head? ≠ some 0) :
    CheckedArrives permissions s (Sized upper r old m n
      (if xs.length < 4 then some (natOfBytes xs, ys) else none)) := by
  cases xs with
  | nil =>
    obtain ⟨u, path, field⟩ := noDigits image start
    exact ⟨u, path, by
      rw [ite_eq_left (by decide), Sized, show natOfBytes [] = 0 by rfl,
        ite_eq_left (Nat.zero_le _)]
      exact ⟨i, data, field⟩⟩
  | cons b tail =>
    have whole := data.whole
    have lt := data.bound
    rw [List.length_append] at whole
    obtain ⟨t, path, result⟩ := nonzeroDigit image start data (by simp) (by omega)
      (by simpa using head)
    by_cases fit : (b :: tail).length < 4
    · rw [ite_eq_left fit] at result ⊢
      obtain ⟨u, setup, cursor⟩ := beginDigits image result
      obtain ⟨v, run, measured⟩ := fold image cursor data rfl
      have size : natOfBytes (b :: tail) < 2 ^ 24 := by
        have h := natOfBytes_lt (b :: tail)
        exact h.trans_le (calc
          _ ≤ 256 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 2 ^ 24 := by decide)
      have suffix := data.drop (k := (b :: tail).length) (by simp)
      rw [List.drop_left] at suffix
      obtain ⟨w, done, ok⟩ := measured.check image size suffix
      exact ⟨w, path.trans (setup.trans (run.trans done)), ok⟩
    rw [ite_eq_right fit] at result ⊢
    exact ⟨t, path, result⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
