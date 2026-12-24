import BtcLean.Impl.ISA.Spend.PushSequence

/-!
  # One push of a sequence

  Checked claims:
  * The bytes of a push sequence hold each token right after the tokens before
    it.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

/-- The reader finds each token at its place. -/
theorem PushSequence.tokenAt {bytes : List UInt8} {tokens : List Token} {i : Nat}
    (seq : PushSequence bytes tokens) (hi : i < tokens.length) :
    ∃ (lt : ((tokens.take i).map Token.byteSize).sum < bytes.length) (rest : List UInt8),
      Token.read bytes[((tokens.take i).map Token.byteSize).sum]
        (bytes.drop (((tokens.take i).map Token.byteSize).sum + 1)) = some (tokens[i], rest) := by
  induction i generalizing bytes tokens with
  | zero =>
    cases bytes with
    | nil => simp [seq.nil_iff.mp rfl] at hi
    | cons op suffix =>
      obtain ⟨head, rest, more, rfl, parse, -⟩ := seq.read
      exact ⟨by simp, rest, by simpa using parse⟩
  | succ i ih =>
    cases bytes with
    | nil => simp [seq.nil_iff.mp rfl] at hi
    | cons op suffix =>
      obtain ⟨head, rest, more, rfl, parse, -, -, tail⟩ := seq.read
      have consumed := Token.read_consumes parse
      obtain ⟨lt, last, read⟩ := ih tail (by simpa using hi)
      have eq := consumed.2.2.1
      have size := consumed.2.2.2
      have sum : (((head :: more).take (i + 1)).map Token.byteSize).sum =
          head.byteSize + ((more.take i).map Token.byteSize).sum := by simp
      have item (k : Nat) (h : k < rest.length) :
          (op :: suffix)[head.byteSize + k]'(by omega) = rest[k] := by
        simp only [eq, List.getElem_drop]
      have more_ (k : Nat) : (op :: suffix).drop (head.byteSize + k) = rest.drop k := by
        rw [← List.drop_drop, ← eq]
      refine ⟨by rw [sum]; omega, last, ?_⟩
      simp only [sum, Nat.add_assoc, more_]
      rw [item _ lt]
      exact read

end BtcLean.Impl.ISA.Spend
