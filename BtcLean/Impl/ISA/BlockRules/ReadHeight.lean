import BtcLean.Impl.ISA.BlockRules.PushNumber

/-!
  # Reading a height from a script

  btcd reads the height at the start of a script. Core compares the start of the script with
  the push of the expected height. These lemmas connect both.

  Checked claims:
  * `push_unique`: a script starts with the push of at most one number.
  * `push_short`: a script that is too short for its first byte starts with no height.
  * `push_read`: a height that a script starts with is the number that btcd reads.
-/

namespace BtcLean.Impl.ISA.BlockRules

open BtcLean.Script BtcLean.Consensus ScriptNum

/-- A push has the length that its first byte gives. -/
private theorem push_cons {v : Int} (bound : -2 ^ 31 ≤ v) (bound' : v < 2 ^ 31) :
    ∃ op data, pushInt64 v = op :: data ∧ data.length = directPushLength op ∧
      pushInt64Value (op :: data) = v := by
  by_cases small : v = -1 ∨ (1 ≤ v ∧ v ≤ 16)
  · have value : (UInt8.ofNat (v + 0x50).toNat).toNat = (v + 0x50).toNat := by
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    refine ⟨_, [], ite_eq_left small, ?_, ?_⟩
    · rw [directPushLength, value, ite_eq_right (by omega), List.length_nil]
    · rw [pushInt64Value, value, ite_eq_right (fun zero => by
        have := congrArg UInt8.toNat zero
        rw [value] at this
        change _ = 0 at this
        omega)]
      omega
  by_cases zero : v = 0
  · subst zero
    exact ⟨0, [], rfl, rfl, rfl⟩
  have five := encode_length_le_five bound bound'
  have pos := encode_length_pos zero
  refine ⟨_, _, pushInt64_large small zero five, ?_, ?_⟩
  · rw [directPushLength, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
  · have back := decode_encode v
    rcases eq : encode v with _ | ⟨x, xs⟩
    · rw [eq] at pos
      exact absurd pos (by simp)
    · rw [eq] at back
      exact back

/-- A script starts with the push of at most one number. -/
theorem push_unique {a b : Int} {s : List UInt8} (la : -2 ^ 31 ≤ a) (ha : a < 2 ^ 31)
    (lb : -2 ^ 31 ≤ b) (hb : b < 2 ^ 31) (one : pushInt64 a <+: s) (two : pushInt64 b <+: s) :
    a = b := by
  obtain ⟨op, d, eq, len, value⟩ := push_cons la ha
  obtain ⟨op', d', eq', len', value'⟩ := push_cons lb hb
  rw [eq] at one
  rw [eq'] at two
  obtain ⟨t, rfl⟩ := one
  obtain ⟨t', same⟩ := two
  simp only [List.cons_append, List.cons.injEq] at same
  obtain ⟨rfl, same⟩ := same
  have := congrArg (List.take d.length) same
  rw [List.take_left' rfl, List.take_left' (len'.trans len.symm)] at this
  rw [← value, ← value', this]

/-- A push of a height that has no opcode. -/
private theorem height_large {op : UInt8} {rest : List UInt8} {h : Nat} (zero : op.toNat ≠ 0)
    (small : ¬(81 ≤ op.toNat ∧ op.toNat ≤ 96)) (high : h < 2 ^ 31)
    (pre : coinbaseHeightPrefix h <+: op :: rest) :
    op.toNat = (encode h).length ∧ encode h <+: rest ∧ op.toNat ≤ 4 := by
  rw [coinbaseHeightPrefix] at pre
  have zero' : (h : Int) ≠ 0 := by
    rintro eq
    rw [eq] at pre
    have := (List.cons_prefix_cons.mp (show (0 : UInt8) :: [] <+: _ from pre)).1
    exact zero (this ▸ rfl)
  have small' : ¬((h : Int) = -1 ∨ (1 ≤ (h : Int) ∧ (h : Int) ≤ 16)) := by
    intro one
    rw [pushInt64, ite_eq_left one] at pre
    have := congrArg UInt8.toNat (List.cons_prefix_cons.mp pre).1
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
    omega
  have four : (encode (h : Int)).length ≤ 4 :=
    encode_length_le (k := 4) (by rw [abs_lt]; omega)
  rw [pushInt64_large small' zero' (by omega)] at pre
  obtain ⟨first, more⟩ := List.cons_prefix_cons.mp pre
  have := congrArg UInt8.toNat first
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
  exact ⟨this.symm, more, by omega⟩

/-- A script that is too short for its first byte starts with no height. -/
theorem push_short {op : UInt8} {rest : List UInt8} {h : Nat} (zero : op.toNat ≠ 0)
    (small : ¬(81 ≤ op.toNat ∧ op.toNat ≤ 96)) (high : h < 2 ^ 31)
    (short : rest.length < op.toNat) : ¬coinbaseHeightPrefix h <+: op :: rest := fun pre => by
  obtain ⟨len, more, -⟩ := height_large zero small high pre
  have := more.length_le
  omega

/-- The bytes of a height give its value. -/
private theorem value_encode (h : Nat) : littleEndianValue (encode h) = h := by
  by_cases zero : h = 0
  · subst zero
    rw [Int.natCast_zero, encode_zero]
    rfl
  obtain ⟨low, top, eq, -⟩ := magnitudeBytes_eq_append zero
  have value := littleEndianValue_magnitudeBytes h
  have steps := encode_steps (v := h) (by rwa [Int.natAbs_natCast])
  rw [steps, signed]
  have up : ¬(h : Int) < 0 := by omega
  simp only [ite_eq_right up]
  rw [eq] at value
  split
  · exact value
  · simp only [littleEndianValue_append, littleEndianValue] at value ⊢
    simpa using value

/-- A height that a script starts with is the number in the bytes behind the first one. -/
theorem push_read {op : UInt8} {rest : List UInt8} {h : Nat} (zero : op.toNat ≠ 0)
    (small : ¬(81 ≤ op.toNat ∧ op.toNat ≤ 96)) (high : h < 2 ^ 31)
    (pre : coinbaseHeightPrefix h <+: op :: rest) :
    littleEndianValue (rest.take (min op.toNat 4)) = h := by
  obtain ⟨len, more, four⟩ := height_large zero small high pre
  rw [Nat.min_eq_left four, len, ← List.prefix_iff_eq_take.mp more, value_encode]

/-- The push of zero. -/
theorem push_zero (rest : List UInt8) : pushInt64 0 <+: 0 :: rest := ⟨rest, rfl⟩

/-- The push of a number with an opcode. -/
theorem push_opcode {op : UInt8} (rest : List UInt8) (low : 81 ≤ op.toNat)
    (high : op.toNat ≤ 96) : pushInt64 (op.toNat - 80) <+: op :: rest := by
  rw [pushInt64, ite_eq_left (by omega)]
  refine ⟨rest, ?_⟩
  have : ((op.toNat : Int) - 80 + 0x50).toNat = op.toNat := by omega
  rw [this, UInt8.ofNat_toNat]
  rfl

end BtcLean.Impl.ISA.BlockRules
