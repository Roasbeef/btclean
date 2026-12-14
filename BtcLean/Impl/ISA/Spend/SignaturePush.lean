import BtcLean.Impl.ISA.Spend.PushSequence
import BtcLean.Script.Spend.EcdsaScripts

/-!
  # The signature push in a legacy key-hash spend

  The first unlocking token supplies the whole signature, including
  its final hash-type byte. Core builds a new CScript from that payload
  for FindAndDelete, even if the original push used a longer encoding.
  The header below is the prefix of the existing Script.pushEncoding.

  Checked claims:
  * The 75/76 and 255/256 transitions select one, two or three
    header bytes, with the two length bytes in little-endian order.
  * The independent reader recovers every payload byte in one token.
  * A two-push scriptSig yields a signature push of at most 523 bytes.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

variable {bytes sig : List UInt8} {signature key : Token}

/-- The header consists of the opcode and any length bytes preceding
the payload in the independent signature encoding. -/
def signatureHeader (bytes : List UInt8) : List UInt8 :=
  (pushEncoding bytes).take ((pushEncoding bytes).length - bytes.length)

/-- Up to the element limit a direct push uses its length as opcode.
PUSHDATA1 adds one length byte and PUSHDATA2 adds the low byte first. -/
theorem signatureHeader_eq (bound : bytes.length ≤ 520) :
    signatureHeader bytes =
      if bytes.length ≤ 75 then [UInt8.ofNat bytes.length]
      else if bytes.length ≤ 255 then [76, UInt8.ofNat bytes.length]
      else [77, UInt8.ofNat bytes.length, UInt8.ofNat (bytes.length / 256)] := by
  by_cases short : bytes.length ≤ 75
  · simp [signatureHeader, pushEncoding_of_length_le short, short]
  have wide : ¬ bytes.length < 76 := by omega
  have fit : bytes.length ≤ 65535 := by omega
  by_cases mid : bytes.length ≤ 255 <;>
    simp [signatureHeader, pushEncoding, short, wide, mid, fit, Nat.add_assoc]

/-- The signature header has one byte through length 75, two through
length 255, and three for every remaining permitted length. -/
theorem signatureHeader_length (bound : bytes.length ≤ 520) :
    (signatureHeader bytes).length =
      if bytes.length ≤ 75 then 1 else if bytes.length ≤ 255 then 2 else 3 := by
  rw [signatureHeader_eq bound]
  split_ifs <;> rfl

/-- Appending the unmodified signature, including its hash type,
to the header gives the complete CScript push. -/
theorem signaturePush (bound : bytes.length ≤ 520) :
    pushEncoding bytes = signatureHeader bytes ++ bytes := by
  rw [signatureHeader_eq bound]
  by_cases short : bytes.length ≤ 75
  · rw [pushEncoding_of_length_le short, ite_eq_left short]
    rfl
  have wide : ¬ bytes.length < 76 := by omega
  have fit : bytes.length ≤ 65535 := by omega
  by_cases mid : bytes.length ≤ 255 <;> simp [pushEncoding, short, wide, mid, fit]

/-- Dropping the actual header recovers every byte of the signature. -/
theorem signaturePayload (bound : bytes.length ≤ 520) :
    (pushEncoding bytes).drop (signatureHeader bytes).length = bytes := by
  rw [signaturePush bound, List.drop_left]

/-- The complete signature push uses exactly the payload length plus
the selected header width. -/
theorem signaturePush_length (bound : bytes.length ≤ 520) :
    (pushEncoding bytes).length =
      (if bytes.length ≤ 75 then 1 else if bytes.length ≤ 255 then 2 else 3) + bytes.length := by
  rw [signaturePush bound, List.length_append, signatureHeader_length bound]

/-- The independent parser reads the opcode, remaining header and
payload as exactly one token with those data and no trailing bytes. -/
theorem signatureHeader_read (bound : bytes.length ≤ 520) :
    ∃ op extra, signatureHeader bytes = op :: extra ∧
      Token.read op (extra ++ bytes) = some (⟨op, bytes⟩, []) := by
  cases head : signatureHeader bytes with
  | nil =>
    have width := signatureHeader_length bound
    rw [head, List.length_nil] at width
    split_ifs at width
  | cons op extra =>
    obtain ⟨first, tail, enc, _, read⟩ := read_pushEncoding bound
    rw [signaturePush bound, head, List.cons_append] at enc
    obtain ⟨rfl, rfl⟩ := List.cons.inj enc
    exact ⟨op, extra, rfl, read⟩

/-- The four lengths on either side of the two header transitions have
the exact opcode and length bytes dictated by their respective widths. -/
theorem signatureHeader_boundaries (bytes : List UInt8) :
    (bytes.length = 75 → signatureHeader bytes = [75]) ∧
    (bytes.length = 76 → signatureHeader bytes = [76, 76]) ∧
    (bytes.length = 255 → signatureHeader bytes = [76, 255]) ∧
    (bytes.length = 256 → signatureHeader bytes = [77, 0, 1]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro n <;>
    rw [signatureHeader_eq (by omega), n] <;> decide

/-- For the first token of a two-push unlocking script the new header
and its original payload form one push, between two and 523 bytes. -/
theorem PushSequence.signaturePush (seq : PushSequence sig [signature, key]) :
    pushEncoding signature.data = signatureHeader signature.data ++ signature.data ∧
    (pushEncoding signature.data).drop (signatureHeader signature.data).length = signature.data ∧
    (∃ op extra, signatureHeader signature.data = op :: extra ∧
      Token.read op (extra ++ signature.data) = some (⟨op, signature.data⟩, [])) ∧
    2 ≤ (pushEncoding signature.data).length ∧ (pushEncoding signature.data).length ≤ 523 := by
  obtain ⟨pos, bound⟩ := seq.bounds signature (by simp)
  refine ⟨Spend.signaturePush bound, signaturePayload bound, signatureHeader_read bound, ?_⟩
  rw [signaturePush_length bound]
  split_ifs <;> omega

end BtcLean.Impl.ISA.Spend
