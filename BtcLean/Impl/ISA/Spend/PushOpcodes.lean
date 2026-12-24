import BtcLean.Impl.ISA.Spend.PushSequence

/-!
  # The opcodes and the size of a push sequence

  Checked claims:
  * Every item of the sequence is a direct push or an explicit PUSHDATA.
  * The last push ends at the end of the script.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

variable {bytes : List UInt8} {tokens prior : List Token} {token : Token}

/-- A nonempty push uses an opcode from 1 to 78. -/
theorem PushSequence.opcodes (seq : PushSequence bytes tokens) (mem : token ∈ tokens) :
    1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78 := by
  induction tokens generalizing bytes with
  | nil => cases mem
  | cons head more ih =>
    cases bytes with
    | nil => exact absurd (seq.nil_iff.mp rfl) (List.cons_ne_nil _ _)
    | cons op suffix =>
      obtain ⟨_, _, _, eq, read, pos, _, rest⟩ := seq.read
      cases eq
      rcases List.mem_cons.mp mem with rfl | mem
      · exact pushBounds read pos
      exact ih rest mem

/-- The last push ends at the end of the script. -/
theorem PushSequence.lastSize (seq : PushSequence bytes (prior ++ [token])) :
    (prior.map Token.byteSize).sum + token.byteSize = bytes.length := by
  have := seq.parses
  rw [Parses, seq.readAll] at this
  simpa using this

end BtcLean.Impl.ISA.Spend
