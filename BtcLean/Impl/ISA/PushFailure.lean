import BtcLean.Impl.ISA.Success

/-!
  # Why the tokenizer rejects a push

  The two binaries have distinct error blocks for a truncated direct
  push, a short length field and a bad payload length. The distinction
  determines the runtime arguments and the return site.

  Checked claims:
  * A live cursor fails to parse iff one of those three cases holds.
    This includes all negative signed PUSHDATA4 lengths.
-/

namespace BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)
open BtcLean.Script

/-- The three ways a live Script token can fail to parse. -/
inductive PushFailure where
  /-- The immediate length in the opcode exceeds the remaining bytes. -/
  | direct
  /-- The bytes after PUSHDATA cannot hold the entire length field. -/
  | header
  /-- The complete length field asks for more bytes than remain. -/
  | payload

/-- The framing condition leading to each error, evaluated on the
original bytes at the live cursor. Only a complete field is read. -/
def FailedAt (m : Memory) (data : Word) (op : UInt8) (pos size : Nat) : PushFailure → Prop
  | .direct => 1 ≤ op.toNat ∧ op.toNat ≤ 75 ∧ size - (pos + 1) < op.toNat
  | .header => ∃ k, Prefix op k ∧ size - (pos + 1) < k
  | .payload => ∃ k, Prefix op k ∧ k ≤ size - (pos + 1) ∧
      size - (pos + 1 + k) < payloadLen m data pos k

/-- A failed read is exactly a truncated fixed push, a truncated length
field or a decoded length exceeding the remaining bytes. -/
theorem failed_read {m : Memory} {tok data : Word} {bytes : List UInt8} {pos : Nat}
    (view : ScriptView m tok data bytes pos) (op : UInt8) :
    Token.read op (bytes.drop (pos + 1)) = none ↔
      ∃ reason, FailedAt m data op pos bytes.length reason := by
  constructor
  · intro bad
    rcases width_cases op with one | ⟨lo, small⟩ | ⟨k, p⟩
    · rw [OpcodeTable.read_of_width_one _ _ one] at bad
      contradiction
    · rw [read_direct small, List.length_drop] at bad
      split at bad
      · contradiction
      · exact ⟨.direct, lo, small, by omega⟩
    · rw [(read_prefixed view p).2] at bad
      by_cases full : k ≤ bytes.length - (pos + 1)
      · refine ⟨.payload, k, p, full, ?_⟩
        split at bad
        · contradiction
        · omega
      · exact ⟨.header, k, p, Nat.lt_of_not_ge full⟩
  · rintro ⟨reason, fail⟩
    cases reason with
    | direct =>
      obtain ⟨_, small, short⟩ := fail
      rw [read_direct small, List.length_drop, ite_eq_right (Nat.not_le.mpr short)]
    | header =>
      obtain ⟨k, p, short⟩ := fail
      rw [(read_prefixed view p).2, ite_eq_right (fun h => Nat.not_le.mpr short h.1)]
    | payload =>
      obtain ⟨k, p, _, short⟩ := fail
      rw [(read_prefixed view p).2, ite_eq_right (fun h => Nat.not_le.mpr short h.2)]

end BtcLean.Impl.ISA.Tokenizer
