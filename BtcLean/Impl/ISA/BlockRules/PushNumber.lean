import BtcLean.Consensus.CoinbaseHeight

/-!
  # The push of a number in steps

  Both nodes write the bytes of the magnitude of a number and then its sign.

  Checked claims:
  * `encode_steps`: the bytes of a number come from the bytes of its magnitude.
  * `pushInt64_large`: a number that has no opcode is pushed with its length.
  * `encode_no_opcode`: a number of one byte that has no opcode has a byte above 16 that is
    not 129.
  * `encode_length_le_five`: a number of 32 bits has at most five bytes.
-/

namespace BtcLean.Impl.ISA.BlockRules

open BtcLean.Script BtcLean.Consensus ScriptNum

/-- The bytes of a number whose magnitude ends with `top`. -/
def signed (v : Int) (low : List UInt8) (top : UInt8) : List UInt8 :=
  if top.toNat < 128 then low ++ [if v < 0 then top + 0x80 else top]
  else low ++ [top, if v < 0 then 0x80 else 0]

/-- The bytes of a number come from the bytes of its magnitude. -/
theorem encode_steps {v : Int} {low : List UInt8} {top : UInt8}
    (h : magnitudeBytes v.natAbs = low ++ [top]) : ScriptNum.encode v = signed v low top := by
  rw [ScriptNum.encode, h, signed]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.reverse_reverse]

/-- A number of 32 bits has at most five bytes. -/
theorem encode_length_le_five {v : Int} (low : -2 ^ 31 ≤ v) (high : v < 2 ^ 31) :
    (ScriptNum.encode v).length ≤ 5 :=
  ScriptNum.encode_length_le (k := 5) (by rw [abs_lt]; omega)

/-- A number other than zero has some bytes. -/
theorem encode_length_pos {v : Int} (zero : v ≠ 0) : 1 ≤ (ScriptNum.encode v).length := by
  rcases h : ScriptNum.encode v with _ | ⟨x, xs⟩
  · have := ScriptNum.decode_encode v
    rw [h, ScriptNum.decode_nil] at this
    exact absurd this.symm zero
  · simp

/-- A number that has no opcode is pushed with its length. -/
theorem pushInt64_large {v : Int} (small : ¬(v = -1 ∨ (1 ≤ v ∧ v ≤ 16))) (zero : v ≠ 0)
    (short : (ScriptNum.encode v).length ≤ 5) :
    pushInt64 v = UInt8.ofNat (ScriptNum.encode v).length :: ScriptNum.encode v := by
  rw [pushInt64, ite_eq_right small, ite_eq_right zero, pushEncoding]
  exact ite_eq_left (by omega)

/-- A number of one byte that has no opcode has a byte above 16 that is not 129. -/
theorem encode_no_opcode {v : Int} (small : ¬(v = -1 ∨ (1 ≤ v ∧ v ≤ 16))) (zero : v ≠ 0)
    (one : (ScriptNum.encode v).length = 1) :
    ∀ x ∈ ScriptNum.encode v, 16 < x.toNat ∧ x.toNat ≠ 129 := by
  obtain ⟨x, eq⟩ := List.length_eq_one_iff.mp one
  have back := ScriptNum.decode_encode v
  have mini := ScriptNum.isMinimal_encode v
  rw [eq] at back mini ⊢
  intro y mem
  obtain rfl := List.mem_singleton.mp mem
  have lt := y.toNat_lt
  simp only [ScriptNum.decode, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.length_nil, littleEndianValue, pow_zero, one_mul] at back
  split at back <;> omega

end BtcLean.Impl.ISA.BlockRules
