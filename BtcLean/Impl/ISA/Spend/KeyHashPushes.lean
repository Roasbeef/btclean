import BtcLean.Impl.ISA.Spend.ZeroSignaturePush
import BtcLean.Impl.ISA.Spend.KeyHash

/-!
  # The input to the key-hash push loop

  A zero-length signature may have a one-, two-, three- or five-byte
  encoding. The reader determines its actual width. Only the first token
  may have an empty payload and the final key is always nonempty.

  Checked claims:
  * The first opcode selects either the width-one case or a data push.
  * The suffix is an ordinary push sequence and a pair fits 1,050 bytes.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

set_option maxRecDepth 65536

/-- An ordinary nonempty-payload sequence may instead start with a
zero-length signature followed by one bounded key. -/
def KeyHashPushes (bytes : List UInt8) (tokens : List Token) : Prop :=
  PushSequence bytes tokens ∨
    ∃ op key, tokens = [⟨op, []⟩, key] ∧ ZeroSignaturePush bytes op key

namespace KeyHashPushes

variable {bytes : List UInt8} {tokens : List Token} {signature key : Token}

/-- Both first-push forms parse through the end of the script. -/
theorem parses (seq : KeyHashPushes bytes tokens) : Parses bytes := by
  rcases seq with seq | ⟨_, _, _, seq⟩ <;> exact seq.parses

/-- The independent reader gives the exact recorded tokens. -/
theorem readAll (seq : KeyHashPushes bytes tokens) : Token.readAll bytes = tokens := by
  rcases seq with seq | ⟨_, _, rfl, seq⟩ <;> exact seq.readAll

/-- The script is empty precisely when its token list is empty. -/
theorem nil_iff (seq : KeyHashPushes bytes tokens) : bytes = [] ↔ tokens = [] := by
  rcases seq with seq | ⟨_, _, rfl, seq⟩
  · exact seq.nil_iff
  simp [List.ne_nil_of_length_pos seq.nonempty]

/-- The last payload remains nonempty and at most 520 bytes even
when the first payload is empty. -/
theorem lastBounds (seq : KeyHashPushes bytes tokens) (last : tokens.getLast? = some key) :
    0 < key.data.length ∧ key.data.length ≤ 520 := by
  rcases seq with seq | ⟨_, _, rfl, seq⟩
  · obtain ⟨_, rfl⟩ := List.getLast?_eq_some_iff.mp last
    exact seq.bounds key (by simp)
  cases Option.some.inj last
  exact seq.bounds

/-- The second token of a pair supplies a nonempty bounded key. -/
theorem keyBounds (seq : KeyHashPushes bytes [signature, key]) :
    0 < key.data.length ∧ key.data.length ≤ 520 :=
  seq.lastBounds rfl

/-- All supported two-token scripts occupy at most 1,050 bytes. -/
theorem pairLength (seq : KeyHashPushes bytes [signature, key]) : bytes.length ≤ 1050 := by
  rcases seq with seq | ⟨_, _, _, seq⟩
  · exact seq.pairLength
  exact seq.length.trans (by decide)

/-- The first opcode is a bounded data push or OP_0. Every later
token comes from an ordinary nonempty push sequence. -/
theorem first (seq : KeyHashPushes bytes tokens) (pos : 0 < bytes.length) :
    ∃ token rest more, tokens = token :: more ∧
      Token.read bytes[0] (bytes.drop 1) = some (token, rest) ∧
      (1 ≤ token.opcode.toNat ∨ token = ⟨0, []⟩) ∧ token.opcode.toNat ≤ 78 ∧
      token.data.length ≤ 520 ∧ PushSequence rest more := by
  rcases seq with seq | ⟨op, key, rfl, seq⟩
  · have full : PushSequence (bytes[0] :: bytes.drop 1) tokens := by
      rw [← List.drop_eq_getElem_cons pos, List.drop_zero]
      exact seq
    obtain ⟨token, rest, more, rfl, read, positive, size, tail⟩ := full.read
    obtain ⟨lo, hi⟩ := pushBounds read positive
    exact ⟨token, rest, more, rfl, read, .inl lo, hi, size, tail⟩
  obtain ⟨tail, suffix, rfl, hi, read, seq⟩ := seq
  refine ⟨⟨op, []⟩, suffix, [key], rfl, read, ?_, hi, Nat.zero_le _, seq⟩
  by_cases zero : op = 0
  · exact .inr (by rw [zero])
  exact .inl (Nat.pos_of_ne_zero fun h => zero (UInt8.toNat_inj.mp h))

end KeyHashPushes

end BtcLean.Impl.ISA.Spend
