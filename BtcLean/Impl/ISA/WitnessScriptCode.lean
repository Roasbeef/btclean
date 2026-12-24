import BtcLean.Impl.ISA.ShaReply
import BtcLean.Script.Sighash.Common
import BtcLean.Script.Spend.WitnessProgram

/-!
  # The script code that btcd signs for a SegWit v0 input

  btcd passes a P2WPKH program to its BIP143 serializer as it is, and the
  serializer writes the P2PKH script code for it. A script with the form of
  such a program contains no signature opcode, so the expansion never applies
  to the script code of a running P2WSH script.

  Checked claims:
  * A P2WPKH program expands to the script that the program runs.
  * Every script of another length is signed as it is.
  * The serialized form of the expanded script consists of the constants that
    the serializer writes one by one.
-/

namespace BtcLean.Impl.ISA.WitnessScriptCode

open BtcLean.Script BtcLean.Script.Sighash BtcLean.Serialize

/-- The bytes are OP_0 and a push of 20 bytes. -/
def KeyHash (raw : List UInt8) : Prop :=
  raw.length = 22 ∧ raw[0]? = some 0 ∧ raw[1]? = some 20

/-- The form can be tested. -/
instance instDecidableKeyHash (raw : List UInt8) : Decidable (KeyHash raw) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The script code that the serializer writes. -/
def expand (raw : List UInt8) : List UInt8 :=
  if KeyHash raw then payToWitnessKeyHashScript (raw.drop 2) else raw

variable {raw program : List UInt8}

/-- A P2WPKH program expands to the script that it runs. -/
theorem expand_program (size : program.length = 20) :
    expand (0 :: 20 :: program) = payToWitnessKeyHashScript program :=
  ite_eq_left ⟨by simp [size], rfl, rfl⟩

/-- Scripts of another length are signed as they are. -/
theorem expand_other (size : raw.length ≠ 22) : expand raw = raw :=
  ite_eq_right fun form => size form.1

/-- The serialized script code of a P2WPKH program. -/
theorem serialize_program (form : KeyHash raw) :
    serializeScriptCode (expand raw) =
      [0x19] ++ [0x76] ++ [0xa9] ++ [0x14] ++ raw.drop 2 ++ [0x88] ++ [0xac] := by
  have size : (raw.drop 2).length = 20 := by rw [List.length_drop, form.1]
  have push : pushEncoding (raw.drop 2) = 0x14 :: raw.drop 2 := by
    simp [pushEncoding, size]
  rw [expand, ite_eq_left form, serializeScriptCode, payToWitnessKeyHashScript, push]
  have count : ([0x76, 0xa9] ++ 0x14 :: raw.drop 2 ++ [0x88, 0xac]).length = 25 := by
    simp [size]
  rw [count, show CompactSize.encode (UInt64.ofNat 25) = [0x19] by decide]
  simp

end BtcLean.Impl.ISA.WitnessScriptCode
