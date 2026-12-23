import BtcLean.Impl.ISA.Spend.ZeroKeyPush

/-!
  # Independent token and stack observations for an empty key

  The original script bytes determine both tokens and their widths.
  The second push puts an empty byte vector above the signature.

  Checked claims:
  * Complete tokenization and the two push bounds characterize the input.
  * The base evaluator returns both stack values for every consensus
    flag set and signature checker.
-/

namespace BtcLean.Impl.ISA.Spend.ZeroKeyPush

open BtcLean.Script BtcLean.Script.Interpreter

variable {sig : List UInt8} {signature : Token} {op : UInt8}

/-- Two reads ending with a zero-length push are equivalent to complete
tokenization with the original opcodes and one bounded payload. -/
theorem pair_iff : ZeroKeyPush sig signature op ↔
    Parses sig ∧ Token.readAll sig = [signature, ⟨op, []⟩] ∧
      signature.opcode.toNat ≤ 78 ∧ signature.data.length ≤ 520 ∧ op.toNat ≤ 78 := by
  constructor
  · intro seq
    refine ⟨seq.parses, seq.readAll, ?_⟩
    obtain ⟨_, _, _, hi, bound, _, last, _⟩ := seq
    exact ⟨hi, bound, last⟩
  rintro ⟨parsed, tokens, hi, bound, last⟩
  cases sig with
  | nil => simp [Token.readAll] at tokens
  | cons head tail =>
    obtain ⟨token, rest, read, after⟩ := (parses_cons ..).mp parsed
    rw [Token.readAll_of_read_some read] at tokens
    obtain ⟨rfl, more⟩ := List.cons.inj tokens
    have first := (Token.read_consumes read).1
    subst head
    cases rest with
    | nil => simp [Token.readAll] at more
    | cons code final =>
      obtain ⟨item, rem, endRead, valid⟩ := (parses_cons ..).mp after
      rw [Token.readAll_of_read_some endRead] at more
      obtain ⟨rfl, nil⟩ := List.cons.inj more
      have second := (Token.read_consumes endRead).1
      simp only at second
      subst code
      rw [Parses, nil, List.map_nil, List.sum_nil] at valid
      have empty := List.length_eq_zero_iff.mp valid.symm
      subst rem
      exact ⟨tail, final, rfl, hi, bound, read, last, endRead⟩

/-- The original unlocking script leaves an empty key on top of the
signature, even if the first push also has zero length. -/
theorem eval (push : ZeroKeyPush sig signature op) (flags : Flags) (checker : SignatureChecker) :
    Script.eval flags .base checker 0 sig [] = .ok [[], signature.data] := by
  have small := push.length
  obtain ⟨tail, rest, rfl, hi, bound, read, lo, last⟩ := push
  rw [Script.eval, evalState, ite_eq_right (by simp at small ⊢; omega),
    run_cons_of_read _ read, step_push hi bound rfl (by decide)]
  dsimp only
  rw [run_cons_of_read _ last, step_push (token := ⟨op, []⟩) lo (Nat.zero_le _) rfl
    (by simp [ExecState.initial])]
  dsimp only
  rw [run_nil]
  rfl

end BtcLean.Impl.ISA.Spend.ZeroKeyPush
