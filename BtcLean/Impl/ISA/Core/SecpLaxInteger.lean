import BtcLean.Impl.ISA.Core.SecpLaxLength

/-!
  # Recovering the encoded INTEGER boundaries

  Recover the skipped sequence width before locating the two
  INTEGERs. Their declared lengths count all padding bytes.

  Checked claims:
  * Successful reads determine the exact length field and suffix.
  * A complete INTEGER round-trips with its trailing bytes.
-/

namespace BtcLean.Impl.ISA.Core.SecpParse

open BtcLean.Secp256k1

variable {xs tail content : List UInt8} {n : Nat}

/-- The skipped prefix contains the length byte and exactly the
number of further bytes selected by its high bit. -/
theorem sequenceLength_of_skip (h : Der.skipSequenceLength xs = some tail) :
    ∃ field, SequenceLength field ∧ xs = field ++ tail := by
  cases xs with
  | nil => contradiction
  | cons tag rest =>
    rw [Der.skipSequenceLength] at h
    split at h
    · exact ⟨[tag], ⟨tag, .inl ⟨rfl, by assumption⟩⟩, by rw [← Option.some.inj h]; rfl⟩
    rename_i long
    split at h
    · rename_i fit
      let count := tag.toNat - 128
      have size : (rest.take count).length = count := List.length_take_of_le fit
      refine ⟨tag :: rest.take count, ⟨tag, .inr ⟨_, rfl, ?_⟩⟩, ?_⟩
      · rw [size]
        unfold count
        omega
      rw [← Option.some.inj h, List.cons_append, List.take_append_drop]
    contradiction

/-- A successful INTEGER length read determines the complete field
including the leading zero bytes that contributed to its width. -/
theorem integerLength_of_read (h : Der.readIntegerLength xs = some (n, tail)) :
    ∃ field, IntegerLength field n ∧ xs = field ++ tail := by
  cases xs with
  | nil => contradiction
  | cons tag rest =>
    rw [Der.readIntegerLength] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨[tag], ⟨tag, .inl ⟨rfl, by assumption, rfl⟩⟩, rfl⟩
    rename_i long
    dsimp only at h
    split at h
    · rename_i fit
      split at h
      · rename_i width
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        let count := tag.toNat - 128
        have size : (rest.take count).length = count := List.length_take_of_le fit
        obtain ⟨a, p, eq, head, drop⟩ := splitLaxDigits (rest.take count)
        refine ⟨tag :: rest.take count, ⟨tag, .inr ⟨a, p, congrArg (tag :: ·) eq, ?_,
          head, ?_, ?_⟩⟩, ?_⟩
        · rw [eq, shortContent, List.length_append, List.length_replicate] at size
          unfold count at size
          omega
        · exact drop ▸ width
        · exact congrArg natOfBytes drop
        rw [List.cons_append, List.take_append_drop]
      cases h
    cases h

/-- A successful INTEGER read used its length field to select
exactly the stated content, leaving every later byte intact. -/
theorem integer_of_read (h : Der.readInteger xs = some (content, tail)) :
    ∃ field, IntegerLength field content.length ∧ xs = [2] ++ field ++ content ++ tail := by
  cases xs with
  | nil => contradiction
  | cons tag rest =>
    rw [Der.readInteger] at h
    split at h
    · subst tag
      cases rd : Der.readIntegerLength rest with
      | none => rw [rd] at h; contradiction
      | some result =>
        obtain ⟨len, bytes⟩ := result
        rw [rd] at h
        dsimp only at h
        split at h
        · rename_i fit
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          obtain ⟨field, measured, eq⟩ := integerLength_of_read rd
          refine ⟨field, ?_, ?_⟩
          · rw [List.length_take_of_le fit]
            exact measured
          rw [eq, List.append_assoc, List.take_append_drop, List.append_assoc]
          rfl
        contradiction
    contradiction

/-- A length field followed by the stated number of content bytes
produces those bytes and the untouched suffix. -/
theorem IntegerLength.integer (h : IntegerLength xs content.length) (tail : List UInt8) :
    Der.readInteger ([2] ++ xs ++ content ++ tail) = some (content, tail) := by
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [Der.readInteger, ite_eq_left rfl, h.read]
  dsimp only
  rw [ite_eq_left (by simp), List.take_left, List.drop_left]

end BtcLean.Impl.ISA.Core.SecpParse
