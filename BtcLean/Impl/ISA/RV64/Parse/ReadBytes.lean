import BtcLean.Impl.ISA.RV64.Parse.Progress
import BtcLean.Transaction.TxIn

/-!
  # Strings of bytes behind their size

  Core reads a script or a witness item as a CompactSize and as many bytes.

  Checked claims:
  * `bytes_none`: if Core refuses, the decoder of a counted list of bytes
    refuses too.
  * `bytes_some`: the bytes that Core reads are the decoded list.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Serialize

variable {n : Nat} {bs rest xs : List UInt8}

/-- A CompactSize and as many bytes. -/
def readBytes (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  (readSize bs).bind fun x => takeBytes x.1.toNat x.2

/-- Bytes are values of one byte. -/
theorem elems_bytes : decodeElems (α := UInt8) n bs = takeBytes n bs := by
  induction n generalizing bs with
  | zero => simp [decodeElems, takeBytes]
  | succ n ih =>
    obtain - | ⟨b, bs⟩ := bs
    · have none : Codec.decode (α := UInt8) [] = none := rfl
      rw [decodeElems, Option.bind_eq_bind, none]
      simp [takeBytes]
    · have one : Codec.decode (b :: bs) = some (b, bs) :=
        Codec.decode_encode b bs
      rw [decodeElems, Option.bind_eq_bind, one, Option.bind_some]
      dsimp only
      rw [ih]
      by_cases enough : n ≤ bs.length <;> simp [takeBytes, enough]

private theorem byte_some (x : UInt8) : Codec.encode x ≠ [] := by
  exact List.cons_ne_nil _ _

/-- Core refuses, and so does the decoder. -/
theorem bytes_none (small : bs.length ≤ sizeLimit) (h : readBytes bs = none) :
    Codec.decode (α := CountedList UInt8) bs = none := by
  cases size : readSize bs with
  | none => exact counted_none byte_some small size
  | some y =>
    obtain ⟨n, t⟩ := y
    rw [readBytes, size, Option.bind_some] at h
    rw [counted_some size, elems_bytes, h]
    rfl

/-- Core reads the decoded bytes. -/
theorem bytes_some (h : readBytes bs = some (xs, rest)) :
    ∃ y : CountedList UInt8, y.val = xs ∧ Codec.decode bs = some (y, rest) := by
  cases size : readSize bs with
  | none =>
    rw [readBytes, size] at h
    simp at h
  | some y =>
    obtain ⟨n, t⟩ := y
    rw [readBytes, size, Option.bind_some, ← elems_bytes] at h
    exact counted_done size h

/-- A string takes at least the byte of its size. -/
theorem bytes_takes (h : readBytes bs = some (xs, rest)) : rest.length + 1 ≤ bs.length := by
  cases size : readSize bs with
  | none =>
    rw [readBytes, size] at h
    simp at h
  | some y =>
    obtain ⟨n, t⟩ := y
    rw [readBytes, size, Option.bind_some] at h
    obtain ⟨_, _, rfl⟩ := takeBytes_some h
    have := size_takes size
    dsimp only
    rw [List.length_drop]
    omega

end BtcLean.Impl.ISA.RV64.Parse
