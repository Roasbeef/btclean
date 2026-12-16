import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxPair
import BtcLean.Impl.ISA.Core.SecpLaxFields

/-!
  # The independent lax DER parse and the reached bytes

  Checked claims:
  * Successful syntax fixes both payloads, while every parse failure returns zero.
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

open Core.SecpParse (shortContent LaxFields)

variable {a b : List UInt8} {p d : Nat}

/-- The recovered layout identifies the two complete contents, without
the outer header, either length field or the ignored trailing bytes. -/
theorem layout (h : LaxFields xs a b p d) :
    payloads xs = some (shortContent a p, shortContent b d) := by
  obtain ⟨seq, lr, ls, rest, skip, left, right, eq⟩ := h.layout
  let trailer := [2] ++ ls ++ shortContent b d ++ rest
  have bytes : xs = 0x30 :: (seq ++ ([2] ++ lr ++ shortContent a p ++ trailer)) := by
    rw [eq]
    simp only [trailer, List.append_assoc, List.cons_append, List.nil_append]
  rw [bytes, payloads, contents, ite_eq_left rfl, skip.skip]
  simp only [Option.bind_eq_bind, Option.bind_some, left.integer, trailer, right.integer]
  rfl

/-- Malformed syntax and scalar overflow are different outcomes. The
former always has a failed field read before either scalar is copied. -/
theorem malformed (bad : Der.parseLax xs = none) : payloads xs = none := by
  cases xs with
  | nil => rfl
  | cons tag rest =>
    rw [payloads, contents]
    rw [Der.parseLax] at bad
    by_cases eq : tag = 0x30
    · rw [ite_eq_left eq] at bad ⊢
      cases seq : Der.skipSequenceLength rest with
      | none => rfl
      | some tail =>
        rw [seq] at bad
        simp only [Option.bind_eq_bind, Option.bind_some]
        cases first : Der.readInteger tail with
        | none => rfl
        | some pair =>
          obtain ⟨l, suffix⟩ := pair
          simp only [first] at bad
          simp only [Option.bind_some]
          cases last : Der.readInteger suffix with
          | none => rfl
          | some pair =>
            obtain ⟨r, endBytes⟩ := pair
            rw [last] at bad
            cases bad
    rw [ite_eq_right eq]
    rfl

/-- The initialized parser reaches the canary check with zero on malformed syntax. -/
theorem failure (image : Linked m) (held : PairHeld r q) (total : q 8 = word n)
    (data : Input m n 0 xs) (bad : Der.parseLax xs = none) :
    CheckedArrives permissions ⟨coreRV64ParseDerLaxBase + 82, q, m⟩ (Failed r m) := by
  have h := pair image held total data
  rw [malformed bad] at h
  exact h

/-- The linked first scan receives both padded payloads at their checked source offsets. -/
theorem success (image : Linked m) (held : PairHeld r q) (total : q 8 = word n)
    (data : Input m n 0 xs) (fields : LaxFields xs a b p d) :
    CheckedArrives permissions ⟨coreRV64ParseDerLaxBase + 82, q, m⟩
      (Pair r m n (some (shortContent a p, shortContent b d))) := by
  rw [← layout fields]
  exact pair image held total data

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
