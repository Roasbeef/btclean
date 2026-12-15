import BtcLean.Impl.ISA.Spend.KeyHashCode
import BtcLean.Impl.ISA.Spend.SignaturePush

/-!
  # Legacy signature deletion at the five key-hash token boundaries

  A comparison starts at an opcode. Bytes inside the pushed key hash
  cannot start another comparison. When the entire signature equals
  the hash, the deletion joins two two-byte fragments of the program.

  Checked claims:
  * The independent token reader visits offsets 0, 1, 2, 23 and 24.
  * Only offset 2 can match the signature push, exactly when the full
    signature including its hash type equals the 20-byte hash.
  * The match count and the retained fragments give the exact output.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {hash sig : List UInt8} {i : Nat}

/-- The candidate offsets are cumulative token widths before the final end cursor. -/
def keyHashCursors (hash : List UInt8) : List Nat :=
  (((Token.readAll (payToPubKeyHashScript hash)).map Token.byteSize).scanl (· + ·) 0).dropLast

/-- The 20-byte hash contributes one 21-byte token, so the next
candidate after offset 2 is offset 23. -/
theorem keyHashCursors_eq (size : hash.length = 20) :
    keyHashCursors hash = [0, 1, 2, 23, 24] := by
  have read := Token.read_pushEncoding (data := hash) (by omega) [136, 172]
  rw [size, show UInt8.ofNat 20 = 20 by rfl] at read
  rw [keyHashCursors, keyHashEncoding size,
    Token.readAll_of_read_some (Token.read_of_lt (by decide) _),
    Token.readAll_of_read_some (Token.read_of_lt (by decide) _),
    Token.readAll_of_read_some read,
    Token.readAll_of_read_some (Token.read_of_lt (by decide) _),
    Token.readAll_of_read_some (Token.read_of_lt (by decide) _), Token.readAll]
  change ([1, 1, 1 + 0 + hash.length, 1, 1].scanl (· + ·) 0).dropLast = _
  rw [size]
  rfl

/-- The canonical push fits after a cursor exactly when the payload
and one direct length byte fit. Larger encodings cannot fit here. -/
theorem keyHashCursor_room (size : hash.length = 20) (bound : sig.length ≤ 520) (i : Nat) :
    (pushEncoding sig).length ≤ ((payToPubKeyHashScript hash).drop i).length ↔
      i + sig.length < 25 := by
  rw [List.length_drop, keyHashLength size, signaturePush_length bound]
  split_ifs <;> omega

/-- Dropping the first three tokens leaves just EQUALVERIFY and CHECKSIG. -/
theorem keyHashTail (size : hash.length = 20) :
    (payToPubKeyHashScript hash).drop 23 = [136, 172] := by
  rw [keyHashEncoding size]
  change (hash ++ [136, 172]).drop 20 = _
  rw [← size, List.drop_left]

/-- At a token boundary the push is a prefix precisely at offset 2
with the entire signature equal to the committed hash. -/
theorem keyHashCursor_prefix (size : hash.length = 20) (bound : sig.length ≤ 520)
    (cursor : i ∈ [0, 1, 2, 23, 24]) :
    pushEncoding sig <+: (payToPubKeyHashScript hash).drop i ↔ i = 2 ∧ sig = hash := by
  have atHash : (payToPubKeyHashScript hash).drop 2 = pushEncoding hash ++ [136, 172] := by
    rw [keyHashEncoding size, pushEncoding_of_length_le (by omega), size]
    rfl
  constructor
  · intro found
    have fit := (keyHashCursor_room size bound i).mp found.length_le
    have short : sig.length ≤ 75 := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at cursor
    rcases cursor with rfl | rfl | rfl | rfl | rfl
    · rw [keyHashEncoding size, List.drop_zero] at found
      exact (not_pushEncoding_prefix_of_lt short (by decide) _ found).elim
    · rw [keyHashEncoding size, List.drop_succ_cons, List.drop_zero] at found
      exact (not_pushEncoding_prefix_of_lt short (by decide) _ found).elim
    · rw [atHash] at found
      exact ⟨rfl, eq_of_pushEncoding_prefix short (by omega) _ found⟩
    · rw [keyHashTail size] at found
      exact (not_pushEncoding_prefix_of_lt short (by decide) _ found).elim
    · rw [show 24 = 23 + 1 by rfl, ← List.drop_drop, keyHashTail size] at found
      exact (not_pushEncoding_prefix_of_lt short (op := 172) (by decide) [] found).elim
  rintro ⟨rfl, rfl⟩
  rw [atHash]
  exact ⟨_, rfl⟩

/-- Comparing the same number of bytes from the current script
cursor and from the encoded signature detects exactly the same case. -/
theorem keyHashCursor_take (size : hash.length = 20) (bound : sig.length ≤ 520)
    (cursor : i ∈ [0, 1, 2, 23, 24]) :
    ((payToPubKeyHashScript hash).drop i).take (pushEncoding sig).length = pushEncoding sig ↔
      i = 2 ∧ sig = hash := by
  rw [eq_comm, ← List.prefix_iff_eq_take, keyHashCursor_prefix size bound cursor]

/-- Keep the actual token starts at which the complete canonical push compares equal. -/
def keyHashMatches (hash sig : List UInt8) : List Nat :=
  (keyHashCursors hash).filter fun i =>
    decide (((payToPubKeyHashScript hash).drop i).take (pushEncoding sig).length = pushEncoding sig)

/-- The scan records exactly one match at offset 2 for an equal hash
and signature, and no match otherwise. -/
theorem keyHashMatches_eq (size : hash.length = 20) (bound : sig.length ≤ 520) :
    keyHashMatches hash sig = if sig = hash then [2] else [] := by
  rw [keyHashMatches, keyHashCursors_eq size]
  have same : ∀ i ∈ [0, 1, 2, 23, 24],
      decide (((payToPubKeyHashScript hash).drop i).take (pushEncoding sig).length =
        pushEncoding sig) = decide (i = 2 ∧ sig = hash) := by
    intro i cursor
    simp only [keyHashCursor_take size bound cursor]
  rw [List.filter_congr same]
  by_cases h : sig = hash <;> simp [h]

/-- There is at most one deletion, with the count determined by
equality of the full payloads. -/
theorem keyHashDeletion_count (size : hash.length = 20) (bound : sig.length ≤ 520) :
    (keyHashMatches hash sig).length = (if sig = hash then 1 else 0) ∧
      (keyHashMatches hash sig).length ≤ 1 := by
  rw [keyHashMatches_eq size bound]
  split <;> decide

/-- The independent deletion leaves the original bytes or joins
the two leading opcodes to the two trailing opcodes around the hash push. -/
theorem keyHashDeletion_bytes (size : hash.length = 20) :
    findAndDelete (payToPubKeyHashScript hash) (pushEncoding sig) =
      if sig = hash then
        (payToPubKeyHashScript hash).take 2 ++ (payToPubKeyHashScript hash).drop 23
      else payToPubKeyHashScript hash := by
  rw [findAndDelete_keyHashCode size, keyHashCode, keyHashTail size, keyHashEncoding size]
  rfl

/-- Removing one full encoded push per match gives the exact length
of the independent deletion result. -/
theorem keyHashDeletion_length (size : hash.length = 20) (bound : sig.length ≤ 520) :
    (findAndDelete (payToPubKeyHashScript hash) (pushEncoding sig)).length =
      25 - (keyHashMatches hash sig).length * (pushEncoding sig).length := by
  rw [findAndDelete_keyHashCode size, keyHashCode_length size, (keyHashDeletion_count size bound).1]
  split
  · subst sig
    rw [signaturePush_length bound, size]
    decide
  simp

/-- The script stays unchanged precisely when the signature differs
from the hash, even if the signature push occurs inside the hash. -/
theorem keyHashDeletion_unchanged (size : hash.length = 20) :
    findAndDelete (payToPubKeyHashScript hash) (pushEncoding sig) =
      payToPubKeyHashScript hash ↔ sig ≠ hash := by
  rw [findAndDelete_keyHashCode size]
  constructor
  · intro same eq
    have len := congrArg List.length same
    rw [keyHashCode_length size, ite_eq_left eq, keyHashLength size] at len
    contradiction
  intro ne
  rw [keyHashCode, ite_eq_right ne]

/-- A one-byte push at offset 3 inside the hash is skipped. All twenty
hash bytes match at offset 2, while changing just the last byte fails. -/
theorem keyHashDeletion_vectors :
    let h : List UInt8 := [1, 128] ++ List.replicate 18 0
    ((payToPubKeyHashScript h).drop 3).take 2 = pushEncoding [128] ∧
      keyHashMatches h [128] = [] ∧ keyHashMatches h h = [2] ∧
      keyHashMatches h ([1, 128] ++ List.replicate 17 0 ++ [1]) = [] := by
  dsimp only
  rw [keyHashMatches_eq (by decide) (by decide), keyHashMatches_eq (by decide) (by decide),
    keyHashMatches_eq (by decide) (by decide)]
  decide

end BtcLean.Impl.ISA.Spend
