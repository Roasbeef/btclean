import BtcLean.Impl.ISA.Spend.EmptySignaturePush

/-!
  # A zero-length signature in a two-push script

  OP_0 and the three length-prefixed encodings of zero consume different
  numbers of bytes. We keep the original opcode and derive the remaining
  program from the token reader. The second push carries the unmodified key.

  Checked claims:
  * Two complete reads consume at most 530 bytes and leave a nonempty key.
  * OP_0 gives the existing empty-signature domain.
  * Evaluation leaves the key above a zero-length signature for every flag word.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

set_option maxRecDepth 65536

/-- The first data push reads zero bytes of payload and leaves exactly
one complete, bounded, nonempty key push. -/
def ZeroSignaturePush (sig : List UInt8) (op : UInt8) (key : Token) : Prop :=
  ∃ tail suffix, sig = op :: tail ∧ op.toNat ≤ 78 ∧
    Token.read op tail = some (⟨op, []⟩, suffix) ∧ PushSequence suffix [key]

namespace ZeroSignaturePush

variable {sig : List UInt8} {op : UInt8} {key : Token}

/-- With opcode zero the length-free encoding is exactly OP_0. -/
theorem zero_iff : ZeroSignaturePush sig 0 key ↔ EmptySignaturePush sig key := by
  constructor
  · rintro ⟨tail, suffix, rfl, _, read, seq⟩
    rw [EmptySignaturePush.readZero] at read
    cases read
    exact ⟨_, rfl, seq⟩
  rintro ⟨suffix, rfl, seq⟩
  exact ⟨suffix, suffix, rfl, by decide, EmptySignaturePush.readZero _, seq⟩

/-- The script contains at least the initial push opcode. -/
theorem nonempty (push : ZeroSignaturePush sig op key) : 0 < sig.length := by
  obtain ⟨_, _, rfl, _⟩ := push
  simp

/-- The script parses through the last byte of the key. -/
theorem parses (push : ZeroSignaturePush sig op key) : Parses sig := by
  obtain ⟨_, _, rfl, _, read, seq⟩ := push
  exact (parses_cons _ _).mpr ⟨_, _, read, seq.parses⟩

/-- The first token retains its original opcode, including any length field. -/
theorem readAll (push : ZeroSignaturePush sig op key) :
    Token.readAll sig = [⟨op, []⟩, key] := by
  obtain ⟨_, _, rfl, _, read, seq⟩ := push
  rw [Token.readAll_of_read_some read, seq.readAll]

/-- The key alone supplies a nonempty payload of at most 520 bytes. -/
theorem bounds (push : ZeroSignaturePush sig op key) :
    0 < key.data.length ∧ key.data.length ≤ 520 := by
  obtain ⟨_, _, _, _, _, seq⟩ := push
  exact seq.bounds key (by simp)

/-- Two pushes include at most two five-byte headers and 520 bytes of key. -/
theorem length (push : ZeroSignaturePush sig op key) : sig.length ≤ 530 := by
  have encoded := push.parses
  rw [Parses, push.readAll] at encoded
  have header (t : Token) : t.byteSize ≤ 5 + t.data.length := by
    unfold Token.byteSize Token.lengthFieldSize
    split_ifs <;> omega
  have keySize := (header key).trans (Nat.add_le_add_left push.bounds.2 5)
  have first : (⟨op, []⟩ : Token).byteSize ≤ 5 := header _
  rw [← encoded]
  simpa using Nat.add_le_add first keySize

/-- The unlocking script leaves the original key above an empty signature
on the stack for every consensus flag word and signature checker. -/
theorem eval (push : ZeroSignaturePush sig op key) (flags : Flags) (checker : SignatureChecker) :
    Script.eval flags .base checker 0 sig [] = .ok [key.data, []] := by
  have small := push.length
  obtain ⟨tail, suffix, rfl, hi, read, seq⟩ := push
  rw [Script.eval, evalState, ite_eq_right (by simp at small ⊢; omega),
    run_cons_of_read _ read, step_push hi (Nat.zero_le _) rfl (by decide)]
  dsimp only
  rw [seq.run _ _ rfl (by simp [ExecState.initial])]
  rfl

end ZeroSignaturePush

end BtcLean.Impl.ISA.Spend
