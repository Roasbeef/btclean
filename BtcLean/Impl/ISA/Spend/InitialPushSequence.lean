import BtcLean.Impl.ISA.Spend.EmptySignaturePush
import BtcLean.Impl.ISA.Spend.KeyHash

/-!
  # The first data push of a key-hash unlocking script

  A regular nonempty push sequence and an OP_0 followed by a single
  key use the same stack loop after the first token. The union does
  not allow an arbitrary zero-payload opcode or an empty final item.

  Checked claims:
  * The first opcode selects the nil or ordinary push path.
  * The suffix is an ordinary sequence and the final key is nonempty.
  * A two-token script in this domain still fits the 1,050-byte bound.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

set_option maxRecDepth 65536

/-- A complete sequence of nonempty pushes may instead begin with
an OP_0 signature when the sole remaining push is a nonempty key. -/
def InitialPushSequence (bytes : List UInt8) (tokens : List Token) : Prop :=
  PushSequence bytes tokens ∨
    ∃ key, tokens = [⟨0, []⟩, key] ∧ EmptySignaturePush bytes key

namespace InitialPushSequence

variable {bytes : List UInt8} {tokens : List Token} {signature key : Token}

/-- Both first-push forms parse through the end of the script. -/
theorem parses (seq : InitialPushSequence bytes tokens) : Parses bytes := by
  rcases seq with seq | ⟨_, _, seq⟩ <;> exact seq.parses

/-- The independent reader gives the exact recorded tokens. -/
theorem readAll (seq : InitialPushSequence bytes tokens) : Token.readAll bytes = tokens := by
  rcases seq with seq | ⟨_, rfl, seq⟩ <;> exact seq.readAll

/-- The script is empty precisely when its token list is empty. -/
theorem nil_iff (seq : InitialPushSequence bytes tokens) : bytes = [] ↔ tokens = [] := by
  rcases seq with seq | ⟨_, rfl, seq⟩
  · exact seq.nil_iff
  simp [List.ne_nil_of_length_pos seq.nonempty]

/-- The last payload remains nonempty and at most 520 bytes even
when the first payload is empty. -/
theorem lastBounds (seq : InitialPushSequence bytes tokens) (last : tokens.getLast? = some key) :
    0 < key.data.length ∧ key.data.length ≤ 520 := by
  rcases seq with seq | ⟨_, rfl, seq⟩
  · obtain ⟨_, rfl⟩ := List.getLast?_eq_some_iff.mp last
    exact seq.bounds key (by simp)
  cases Option.some.inj last
  exact seq.bounds

/-- The second token of a pair supplies a nonempty bounded key. -/
theorem keyBounds (seq : InitialPushSequence bytes [signature, key]) :
    0 < key.data.length ∧ key.data.length ≤ 520 :=
  seq.lastBounds rfl

/-- Both supported two-token scripts occupy at most 1,050 bytes. -/
theorem pairLength (seq : InitialPushSequence bytes [signature, key]) : bytes.length ≤ 1050 := by
  rcases seq with seq | ⟨_, _, seq⟩
  · exact seq.pairLength
  exact seq.length.trans (by decide)

/-- The first opcode is a bounded data push or OP_0. Every later
token comes from an ordinary nonempty push sequence. -/
theorem first (seq : InitialPushSequence bytes tokens) (pos : 0 < bytes.length) :
    ∃ token rest more, tokens = token :: more ∧
      Token.read bytes[0] (bytes.drop 1) = some (token, rest) ∧
      (1 ≤ token.opcode.toNat ∨ token = ⟨0, []⟩) ∧ token.opcode.toNat ≤ 78 ∧
      token.data.length ≤ 520 ∧ PushSequence rest more := by
  rcases seq with seq | ⟨key, rfl, seq⟩
  · have full : PushSequence (bytes[0] :: bytes.drop 1) tokens := by
      rw [← List.drop_eq_getElem_cons pos, List.drop_zero]
      exact seq
    obtain ⟨token, rest, more, rfl, read, positive, size, tail⟩ := full.read
    obtain ⟨lo, hi⟩ := pushBounds read positive
    exact ⟨token, rest, more, rfl, read, .inl lo, hi, size, tail⟩
  obtain ⟨read, tail⟩ := seq.first pos
  exact ⟨⟨0, []⟩, _, [key], rfl, read, .inr rfl, by decide, by decide, tail⟩

end InitialPushSequence

end BtcLean.Impl.ISA.Spend
