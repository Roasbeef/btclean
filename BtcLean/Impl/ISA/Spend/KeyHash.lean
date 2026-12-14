import BtcLean.Impl.ISA.Spend.PushSequence
import BtcLean.Script.SigOps.Templates

/-!
  # Byte and parser bounds at a legacy key-hash spend

  The unlocking script contains two pushes. Their length fields may
  use any of the four supported encodings, including nonminimal ones.

  Checked claims:
  * The unlocking script is at most 1,050 bytes.
  * The standard key-hash locking script contains 25 bytes.
  * The tokenizer reads the 20-byte hash as a single payload.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

variable {sig h : List UInt8} {signature key : Token}

/-- Two nonempty pushes of at most 520 bytes occupy at most
1,050 bytes, even with two four-byte length fields. -/
theorem PushSequence.pairLength (seq : PushSequence sig [signature, key]) : sig.length ≤ 1050 := by
  have encoded := seq.parses
  rw [Parses, seq.readAll] at encoded
  have bound (t : Token) (mem : t ∈ [signature, key]) : t.byteSize ≤ 525 := by
    have size := (seq.bounds t mem).2
    unfold Token.byteSize Token.lengthFieldSize
    split_ifs <;> omega
  rw [← encoded]
  simpa using Nat.add_le_add (bound signature (by simp)) (bound key (by simp))

/-- A 20-byte key hash uses a direct push between OP_HASH160 and
OP_EQUALVERIFY in the standard P2PKH locking script. -/
theorem keyHashEncoding (size : h.length = 20) :
    payToPubKeyHashScript h = 118 :: 169 :: 20 :: (h ++ [136, 172]) := by
  simp [payToPubKeyHashScript, pushEncoding, size]

/-- The full P2PKH script occupies exactly 25 bytes. -/
theorem keyHashLength (size : h.length = 20) :
    (payToPubKeyHashScript h).length = 25 := by
  simp [keyHashEncoding size, size]

/-- The independent tokenizer reads all five opcodes and treats
the 20 bytes of the key hash as data, whatever their values. -/
theorem keyHashParses (size : h.length = 20) : Parses (payToPubKeyHashScript h) := by
  rw [keyHashEncoding size]
  have read := Token.read_pushEncoding (data := h) (by omega) [136, 172]
  rw [size] at read
  refine (parses_cons _ _).mpr ⟨⟨118, []⟩, _, rfl, ?_⟩
  refine (parses_cons _ _).mpr ⟨⟨169, []⟩, _, rfl, ?_⟩
  refine (parses_cons _ _).mpr ⟨_, _, read, ?_⟩
  exact (parses_cons _ _).mpr ⟨⟨136, []⟩, [172], rfl,
    (parses_cons _ _).mpr ⟨⟨172, []⟩, [], rfl, parses_nil⟩⟩

end BtcLean.Impl.ISA.Spend
