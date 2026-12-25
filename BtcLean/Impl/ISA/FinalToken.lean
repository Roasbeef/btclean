import BtcLean.Impl.ISA.LoopFetch

/-!
  # The data of the last token of a script as a Go slice

  btcd's finalOpcodeData returns the data of the last token of a script. This module
  does not depend on the architecture.

  Checked claims:
  * The slice that the tokenizer stores for a token lies in the script.
  * After one more token, the last token of the rest is the last token of the
    script.
-/

namespace BtcLean.Impl.ISA.FinalToken

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Script (Token)

/-- The last token of a script. For an empty script it is an empty token. -/
def last (bytes : List UInt8) : Token := (Token.readAll bytes).getLast?.getD ⟨0, []⟩

/-- The three words are a Go slice with the data of the token. The data lies in the
script. -/
def Slice (data : Word) (bytes : List UInt8) (t : Token) (ptr len cap : Word) : Prop :=
  len = word t.data.length ∧ t.data.length ≤ cap.toNat ∧ cap.toNat < 2 ^ 63 ∧
  (t.data ≠ [] → ∃ k, ptr = data + word k ∧ k + t.data.length ≤ bytes.length ∧
    t.data = (bytes.drop k).take t.data.length)

variable {data : Word} {bytes rest : List UInt8} {pos cap : Nat} {t : Token}

/-- The slice of an empty token. -/
theorem Slice.zero : Slice data bytes ⟨0, []⟩ 0 0 0 :=
  ⟨rfl, Nat.zero_le _, by decide, fun no => absurd rfl no⟩

/-- The slice that Next stores for a token. -/
theorem Slice.read (lt : pos < bytes.length)
    (parsed : Token.read bytes[pos] (bytes.drop (pos + 1)) = some (t, rest))
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63) :
    Slice data bytes t (sliceBase data pos cap t.opcode) (word t.data.length)
      (sliceCapacity pos cap t.opcode) := by
  obtain ⟨-, consumed, -, size⟩ := Token.read_consumes parsed
  have total : pos + t.byteSize ≤ bytes.length := by
    simp only [List.length_cons, List.length_drop] at size
    omega
  obtain ⟨short, bound⟩ := Loop.pushed_room parsed total fits limit
  refine ⟨rfl, short, bound, fun some' => ?_⟩
  refine ⟨_, Loop.pushed_place parsed total fits some', ?_, ?_⟩
  · unfold Token.byteSize at total
    omega
  · rw [← List.drop_drop, (Token.read_consumes parsed).1, ← consumed, List.take_left]

/-- One token more. -/
theorem last_step (lt : pos < bytes.length)
    (parsed : Token.read bytes[pos] (bytes.drop (pos + 1)) = some (t, rest)) (t' : Token) :
    (Token.readAll (bytes.drop pos)).getLast?.getD t' =
      (Token.readAll rest).getLast?.getD t := by
  rw [List.drop_eq_getElem_cons lt, Token.readAll_of_read_some parsed]
  cases Token.readAll rest <;> simp [List.getLast?_cons]

end BtcLean.Impl.ISA.FinalToken
