import BtcLean.Impl.ISA.Spend.ZeroSignaturePush

/-!
  # The four encodings of a zero-length signature

  A nonzero direct push cannot yield an empty payload. Beyond the direct
  pushes the length field is canonical little-endian data, so every byte
  of that field must be zero. We retain the original encoded prefix.

  Checked claims:
  * The checked first read accepts exactly 00, 4c00, 4d0000 or 4e00000000.
  * Each of those prefixes leaves the entire independent key push intact.
-/

namespace BtcLean.Impl.ISA.Spend.ZeroSignaturePush

open BtcLean.Script BtcLean.Serialize

variable {sig tail suffix : List UInt8} {op : UInt8} {key : Token}

private theorem emptyRead (read : Token.read op tail = some (⟨op, []⟩, suffix)) :
    (Token.directPushLength op).getD 0 = 0 ∧
      tail = encodeBitVecLE (Token.lengthFieldSize op) 0 ++ suffix := by
  unfold Token.read at read
  cases hf : decodeBitVecLE (Token.lengthFieldSize op) tail with
  | none => simp [hf] at read
  | some pair =>
    obtain ⟨field, body⟩ := pair
    let n := (Token.directPushLength op).getD field.toNat
    rw [hf] at read
    change (if (body.take n).length = n then
      some (Token.mk op (body.take n), body.drop n) else none) = some (⟨op, []⟩, suffix) at read
    split at read
    · rename_i size
      obtain ⟨data, rest⟩ := Prod.mk.inj (Option.some.inj read)
      have nil := congrArg Token.data data
      change body.take n = [] at nil
      rw [nil, List.length_nil] at size
      rw [← size, List.drop_zero] at rest
      subst body
      have empty : field = 0 := by
        by_cases direct : op.toNat ≤ 75
        · have width : Token.lengthFieldSize op = 0 := by
            unfold Token.lengthFieldSize
            split_ifs <;> first | rfl | subst op; contradiction
          apply BitVec.eq_of_toNat_eq
          have small : field.toNat < 1 := lt_of_lt_of_eq field.isLt (by rw [width])
          exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ small)
        apply BitVec.eq_of_toNat_eq
        simpa [n, Token.directPushLength, direct] using size.symm
      subst field
      exact ⟨by simpa [n] using size.symm, decodeBitVecLE_canonical _ _ _ _ hf⟩
    contradiction

/-- Reading an empty signature and one nonempty key is equivalent to
one of the four exact zero-length prefixes followed by the key push. -/
theorem encodings : ZeroSignaturePush sig op key ↔
    ∃ suffix, PushSequence suffix [key] ∧
      ((op = 0 ∧ sig = 0 :: suffix) ∨
       (op = 76 ∧ sig = 76 :: 0 :: suffix) ∨
       (op = 77 ∧ sig = 77 :: 0 :: 0 :: suffix) ∨
       (op = 78 ∧ sig = 78 :: 0 :: 0 :: 0 :: 0 :: suffix)) := by
  constructor
  · rintro ⟨tail, suffix, rfl, hi, read, seq⟩
    obtain ⟨zero, rfl⟩ := emptyRead read
    have choices : op = 0 ∨ op = 76 ∨ op = 77 ∨ op = 78 := by
      by_cases direct : op.toNat ≤ 75
      · left
        apply UInt8.toNat_inj.mp
        simpa [Token.directPushLength, direct] using zero
      right
      simp only [← UInt8.toNat_inj]
      change op.toNat = 76 ∨ op.toNat = 77 ∨ op.toNat = 78
      omega
    refine ⟨suffix, seq, ?_⟩
    rcases choices with rfl | rfl | rfl | rfl
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    exact .inr (.inr (.inr ⟨rfl, rfl⟩))
  rintro ⟨suffix, seq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    exact ⟨_, suffix, rfl, by decide, rfl, seq⟩

end BtcLean.Impl.ISA.Spend.ZeroSignaturePush
