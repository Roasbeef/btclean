import BtcLean.Impl.ISA.Prefix

/-!
  # Slicing after the PUSHDATA header

  Both targets subtract the opcode and length field from the script
  length and capacity before reading the body.

  Checked claims:
  * A complete header fits in both length and capacity.
  * The machine subtraction gives the remaining length in bytes.
  * A complete payload fits the slice, begins at the computed pointer
    if nonempty, and consumes the same bytes in the independent parser.
  * Stack writes that preserve the script also preserve the field.
-/

namespace BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.Btcd.RiscV

/-- Go advances from the length field to the body only if the new slice
has nonzero capacity. -/
def payloadBase (data : Word) (pos k cap : Nat) : Word :=
  data + word (pos + 1) + (if cap - (pos + 1 + k) = 0 then 0 else word k)

/-- Subtracting the field and the opcode leaves the remaining bytes. -/
theorem after_header {pos size k : Nat} (lt : pos < size) (fit : k ≤ size - (pos + 1)) :
    word (size - pos) - word k + (-1) = word (size - (pos + 1 + k)) := by
  rw [word_sub (by omega : k ≤ size - pos), BitVec.add_neg_eq_sub]
  have delta : size - (pos + 1 + k) = size - pos - k - 1 := by omega
  rw [delta]
  exact word_sub (by omega : 1 ≤ size - pos - k)

/-- A complete length field inside a represented slice also fits its capacity. -/
theorem field_bounds {k pos size cap : Nat} (fits : size ≤ cap) (bound : cap < 2 ^ 63)
    (full : k ≤ size - (pos + 1)) :
    k ≤ (word (size - (pos + 1))).toNat ∧ k ≤ (word (cap - (pos + 1))).toNat ∧
      (word k).toNat ≤ (word (size - (pos + 1))).toNat := by
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : size - (pos + 1) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : cap - (pos + 1) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  omega

open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)

/-- Two representations of the same script give the same complete length
field, even when stack slots and the opcode ordinal have changed. -/
theorem payloadLen_eq {m m' : Memory} {tok data : Word} {pos k : Nat} {bytes : List UInt8}
    (view : ScriptView m tok data bytes pos) (after : ScriptView m' tok data bytes pos)
    (full : k ≤ bytes.length - (pos + 1)) :
    payloadLen m' data pos k = payloadLen m data pos k := by
  unfold payloadLen
  apply congrArg BitVec.toNat
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [readLE, readLE, ih (by omega)]
    have byte : m' (data + word (pos + 1) + BitVec.ofNat 64 k) =
        m (data + word (pos + 1) + BitVec.ofNat 64 k) := by
      rw [BitVec.add_assoc, word, ← BitVec.ofNat_add]
      exact (after.contents (pos + 1 + k) (by omega)).trans (view.contents _ _).symm
    rw [byte]

/-- A nonempty payload fits strictly inside the original capacity at
its first byte, so the guarded offset selects its first address. -/
theorem payloadBase_eq {data : Word} {pos k cap : Nat} (room : pos + 1 + k < cap) :
    payloadBase data pos k cap = data + word (pos + 1 + k) := by
  rw [payloadBase, ite_eq_right (by omega), BitVec.add_assoc, word, word, ← BitVec.ofNat_add]

/-- A complete payload cannot take the unsigned slice-capacity panic. -/
theorem payload_capacity {start n cap : Nat} (fits : start + n ≤ cap) (limit : cap < 2 ^ 63) :
    (word n).toNat ≤ (word (cap - start)).toNat := by
  rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- If the entire prefixed push fits, the independent parser consumes its
header and exactly the decoded number of bytes. -/
theorem read_payload {m : Memory} {tok data : Word} {pos k : Nat} {bytes : List UInt8}
    {op : UInt8} (view : ScriptView m tok data bytes pos) (p : Prefix op k)
    (full : pos + 1 + k + payloadLen m data pos k ≤ bytes.length) :
    let n := payloadLen m data pos k
    Script.Token.read op (bytes.drop (pos + 1)) =
      some (⟨op, (bytes.drop (pos + 1 + k)).take n⟩, bytes.drop (pos + 1 + k + n)) := by
  exact (read_prefixed view p).2.trans (ite_eq_left (by constructor <;> omega))

end BtcLean.Impl.ISA.Tokenizer
