import BtcLean.Impl.ISA.Spend.PushSequence

/-!
  # An OP_0 signature followed by a nonempty key

  The first opcode must be OP_0. The independent reader requires exactly
  one nonempty data push after it. The key may use any permitted length
  prefix and may contain any bytes within the element bound.

  Checked claims:
  * The two tokens exhaust the exact script in at most 526 bytes.
  * The old domain of nonempty pushes excludes this script.
  * Evaluation places the original key above the empty signature.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

set_option maxRecDepth 65536

/-- The script contains exactly OP_0 and one complete nonempty
push carrying the public key. -/
def EmptySignaturePush (sig : List UInt8) (key : Token) : Prop :=
  ∃ suffix, sig = 0 :: suffix ∧ PushSequence suffix [key]

namespace EmptySignaturePush

variable {sig : List UInt8} {key : Token}

/-- OP_0 consumes only the opcode and produces no data bytes. -/
theorem readZero (suffix : List UInt8) :
    Token.read 0 suffix = some (⟨0, []⟩, suffix) := by
  simp [Token.read, Token.directPushLength, Token.lengthFieldSize, Serialize.decodeBitVecLE]

/-- An OP_0 signature still gives a nonempty unlocking script. -/
theorem nonempty (push : EmptySignaturePush sig key) : 0 < sig.length := by
  obtain ⟨_, rfl, _⟩ := push
  simp

/-- The first checked read leaves exactly the complete key push. -/
theorem first (push : EmptySignaturePush sig key) (pos : 0 < sig.length) :
    Token.read sig[0] (sig.drop 1) = some (⟨0, []⟩, sig.drop 1) ∧
      PushSequence (sig.drop 1) [key] := by
  obtain ⟨suffix, rfl, seq⟩ := push
  exact ⟨readZero suffix, seq⟩

/-- The unlocking script parses through the last byte of the key. -/
theorem parses (push : EmptySignaturePush sig key) : Parses sig := by
  obtain ⟨suffix, rfl, seq⟩ := push
  exact (parses_cons _ _).mpr ⟨_, _, readZero _, seq.parses⟩

/-- The entire script yields just the empty push and the given key. -/
theorem readAll (push : EmptySignaturePush sig key) :
    Token.readAll sig = [⟨0, []⟩, key] := by
  obtain ⟨suffix, rfl, seq⟩ := push
  rw [Token.readAll_of_read_some (readZero _), seq.readAll]

/-- The key remains a nonempty push within the element limit. -/
theorem bounds (push : EmptySignaturePush sig key) :
    0 < key.data.length ∧ key.data.length ≤ 520 := by
  obtain ⟨_, _, seq⟩ := push
  exact seq.bounds key (by simp)

/-- One OP_0 followed by one key push occupies at most 526 bytes. -/
theorem length (push : EmptySignaturePush sig key) : sig.length ≤ 526 := by
  have size := push.bounds.2
  have encoded := push.parses
  rw [Parses, push.readAll] at encoded
  have bound : key.byteSize ≤ 525 := by
    unfold Token.byteSize Token.lengthFieldSize
    split_ifs <;> omega
  rw [← encoded]
  simpa [show (⟨0, []⟩ : Token).byteSize = 1 by decide] using Nat.add_le_add_left bound 1

/-- The initial empty push excludes every all-nonempty push sequence. -/
theorem not_pushSequence (push : EmptySignaturePush sig key) (tokens : List Token) :
    ¬PushSequence sig tokens := by
  intro seq
  have same := seq.readAll
  rw [push.readAll] at same
  subst tokens
  exact Nat.lt_irrefl 0 (seq.bounds ⟨0, []⟩ (by simp)).1

/-- The main stack has exactly the original key above an empty
signature after evaluating the unlocking script. -/
theorem eval (push : EmptySignaturePush sig key) (flags : Flags) (checker : SignatureChecker) :
    Script.eval flags .base checker 0 sig [] = .ok [key.data, []] := by
  have small := push.length
  obtain ⟨suffix, rfl, seq⟩ := push
  rw [Script.eval, evalState, ite_eq_right (by simp at small ⊢; omega),
    run_cons_of_read _ (readZero suffix), step_push (by decide) (by decide) rfl (by decide)]
  dsimp only
  rw [seq.run _ _ rfl (by simp [ExecState.initial])]
  rfl

end EmptySignaturePush

end BtcLean.Impl.ISA.Spend
