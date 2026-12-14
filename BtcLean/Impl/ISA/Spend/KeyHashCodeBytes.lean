import BtcLean.Impl.ISA.Spend.KeyHashCode

/-!
  # The legacy P2PKH script-code field in the signature preimage

  A byte equal to OP_CODESEPARATOR inside the key hash belongs to
  the 20-byte push. Legacy serialization copies the whole push or
  FindAndDelete has already removed it.

  Checked claims:
  * Neither result contains a code separator at a token boundary.
  * The serialized field is the exact script code prefixed with 4 or 25.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {hash sig : List UInt8}

private def Whole (code : List UInt8) : Prop :=
  Sighash.countCodeSeparators code = 0 ∧ Sighash.removeCodeSeparators code = code

private theorem step {op : UInt8} {tail rest : List UInt8} {token : Token}
    (read : Token.read op tail = some (token, rest)) (keep : op ≠ Sighash.opCodeSeparator)
    (next : Whole rest) : Whole (op :: tail) := by
  have cut := (Token.read_consumes read).2.2.1
  unfold Whole
  rw [Sighash.countCodeSeparators, Sighash.removeCodeSeparators]
  split
  · rename_i h
    rw [read] at h
    cases h
  · rename_i _ _ h
    rw [read] at h
    cases h
    rw [ite_eq_right keep, ite_eq_right keep, next.1, next.2, cut, List.take_append_drop]
    exact ⟨rfl, rfl⟩

/-- Neither result of legacy signature removal contains an opcode
separator. Even 0xab inside the commitment is retained verbatim. -/
theorem keyHashCode_separators (size : hash.length = 20) :
    Sighash.countCodeSeparators (keyHashCode hash sig) = 0 ∧
    Sighash.removeCodeSeparators (keyHashCode hash sig) = keyHashCode hash sig := by
  have outer (tail : List UInt8) (next : Whole tail) : Whole (118 :: 169 :: tail) :=
    step (Token.read_of_lt (by decide) _) (by decide)
      (step (Token.read_of_lt (by decide) _) (by decide) next)
  have empty : Whole [] := by
    simp [Whole, Sighash.countCodeSeparators, Sighash.removeCodeSeparators]
  have last : Whole [136, 172] :=
    step (Token.read_of_lt (by decide) _) (by decide)
      (step (Token.read_of_lt (by decide) _) (by decide) empty)
  unfold keyHashCode
  split
  · exact outer _ last
  · rw [keyHashEncoding size]
    have read := Token.read_pushEncoding (data := hash) (by omega) [136, 172]
    rw [size] at read
    exact outer _ (step read (by decide) last)

/-- The serialized script-code field starts with CompactSize 4 or 25
and contains exactly the four opcodes or all 25 locking bytes. -/
theorem serializeLegacyScriptCode_keyHashCode (size : hash.length = 20) :
    Sighash.serializeLegacyScriptCode (keyHashCode hash sig) =
      if sig = hash then [4, 118, 169, 136, 172] else 25 :: payToPubKeyHashScript hash := by
  obtain ⟨count, kept⟩ := keyHashCode_separators (sig := sig) size
  rw [Sighash.serializeLegacyScriptCode, count, kept, keyHashCode_length size, keyHashCode]
  split <;> rfl

end BtcLean.Impl.ISA.Spend
