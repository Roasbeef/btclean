import BtcLean.Impl.ISA.Spend.ZeroSignaturePush

/-!
  # An empty second data push

  The second token pushes an empty byte vector. The first token may
  also be empty. Both original opcodes and the exact bytes of their
  length fields remain visible to the client proofs.

  Checked claims:
  * The two reads cover the entire script and retain both opcodes.
  * The script occupies between one and 530 bytes.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

/-- The unlocking script reads one bounded data push and then an empty
push with the given opcode, with no bytes left over. -/
def ZeroKeyPush (sig : List UInt8) (signature : Token) (op : UInt8) : Prop :=
  ∃ tail rest, sig = signature.opcode :: tail ∧
    signature.opcode.toNat ≤ 78 ∧ signature.data.length ≤ 520 ∧
    Token.read signature.opcode tail = some (signature, op :: rest) ∧ op.toNat ≤ 78 ∧
    Token.read op rest = some (⟨op, []⟩, [])

namespace ZeroKeyPush

variable {sig : List UInt8} {signature : Token} {op : UInt8}

/-- Both pushes are present even when both payloads are empty. -/
theorem nonempty (push : ZeroKeyPush sig signature op) : 0 < sig.length := by
  obtain ⟨_, _, rfl, _⟩ := push
  simp

/-- The tokenizer consumes the entire script. -/
theorem parses (push : ZeroKeyPush sig signature op) : Parses sig := by
  obtain ⟨_, _, rfl, _, _, read, _, last⟩ := push
  exact (parses_cons _ _).mpr ⟨_, _, read, (parses_cons _ _).mpr ⟨_, _, last, parses_nil⟩⟩

/-- The tokenizer retains the first token and the original opcode of
the empty second push. -/
theorem readAll (push : ZeroKeyPush sig signature op) :
    Token.readAll sig = [signature, ⟨op, []⟩] := by
  obtain ⟨_, _, rfl, _, _, read, _, last⟩ := push
  rw [Token.readAll_of_read_some read, Token.readAll_of_read_some last]
  rw [Token.readAll]

/-- Two headers of at most five bytes and a single payload of at most
520 bytes fit within 530 bytes. -/
theorem length (push : ZeroKeyPush sig signature op) : sig.length ≤ 530 := by
  have encoded := push.parses
  rw [Parses, push.readAll] at encoded
  have header (t : Token) : t.byteSize ≤ 5 + t.data.length := by
    unfold Token.byteSize Token.lengthFieldSize
    split_ifs <;> omega
  obtain ⟨_, _, _, _, bound, _⟩ := push
  have first := (header signature).trans (Nat.add_le_add_left bound 5)
  have last : (⟨op, []⟩ : Token).byteSize ≤ 5 := header _
  rw [← encoded]
  simpa using Nat.add_le_add first last

end ZeroKeyPush
end BtcLean.Impl.ISA.Spend
