import BtcLean.Impl.ISA.Spend.AnswerVerdict
import BtcLean.Impl.ISA.Spend.DataPushes
import BtcLean.Impl.ISA.Spend.SimpleStep
import BtcLean.Script.SigOps.Templates

/-!
  # Common scripts are simple

  The machine proofs of EvalScript bound the stack and need a bound for the
  number of tokens. This module gives both for the output scripts that pay
  to a key, to a key hash and to a script hash.

  Checked claims:
  * `eval_simple_length`: a simple script adds at most one element for each
    token.
  * The three output scripts and all sequences of data pushes are simple.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {c : Context} {ctx : SpendContext} {flags : Flags} {code data tail : List UInt8}
  {n m : Nat} {stack rows : List (List UInt8)}

/-- A successful run adds at most one element for each token. -/
private theorem run_length (simple : SimpleScript n code)
    (old : c.sigVersion.isPreTapscript = true)
    (checker : c.checker = ctx.signatureChecker none none) :
    ∀ (stack : List (List UInt8)) (count position : Nat) (weight : Int) (s : ExecState),
      count ≤ 201 → stack.length + n ≤ 1000 →
      run c code (simpleState stack count position weight) = .ok s →
      s.stack.length ≤ stack.length + n := by
  induction simple using SimpleScript.rule with
  | done =>
    intro stack count position weight s _ _ ran
    rw [run_nil] at ran
    split_ifs at ran
    cases ran
    exact Nat.le_add_right _ _
  | broken read =>
    intro stack count position weight s _ _ ran
    rw [run_cons_of_read_none _ read] at ran
    cases ran
  | token read simple _ ih =>
    intro stack count position weight s counted few ran
    rw [run_simple (ctx := ctx) read simple (by omega) counted old checker] at ran
    split_ifs at ran
    cases effect : simpleEffect (checkSigAnswer c.flags ctx c.sigVersion c.script) _ _ stack with
    | error e =>
      rw [effect] at ran
      cases ran
    | ok rows =>
      rw [effect] at ran
      have grown := simpleEffect_length effect
      have := ih rows _ _ _ s (by omega) (by omega) ran
      omega

/-- The stack after a simple script has at most one more element for each
token. -/
theorem eval_simple_length (simple : SimpleScript n code) (few : stack.length + n ≤ 1000)
    (done : eval flags .base (ctx.signatureChecker none none) 0 code stack = .ok rows) :
    rows.length ≤ stack.length + n := by
  unfold eval evalState at done
  split_ifs at done
  · cases done
  · cases ran : run ⟨flags, .base, ctx.signatureChecker none none, code⟩ code
      (ExecState.initial stack 0) with
    | error e =>
      rw [ran] at done
      cases done
    | ok s =>
      rw [ran] at done
      cases done
      exact run_length (ctx := ctx) simple rfl rfl stack 0 0 0 s (by omega) few ran

/-- More tokens may be allowed. -/
theorem SimpleScript.mono (simple : SimpleScript n code) (le : n ≤ m) : SimpleScript m code := by
  induction simple using SimpleScript.rule generalizing m with
  | done => exact .done
  | broken read =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le le)
    exact .broken read
  | token read simple _ ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le le)
    exact .token read simple (ih (by omega))

/-- A direct push in front of a simple script. -/
theorem SimpleScript.push (rest : SimpleScript n tail) (short : data.length < 0x4c) :
    SimpleScript (n + 1) (pushEncoding data ++ tail) := by
  rw [pushEncoding, ite_eq_left short]
  refine .token (Token.read_pushEncoding short tail) (.inl ?_) rest
  rw [UInt8.toNat_ofNat_of_lt' (by unfold UInt8.size; omega)]
  omega

/-- A simple opcode in front of a simple script. -/
theorem SimpleScript.opcode {op : UInt8} (rest : SimpleScript n tail)
    (mem : op ∈ ([0x76, 0xa9, 0x87, 0x88, 0xac] : List UInt8)) :
    SimpleScript (n + 1) (op :: tail) :=
  .token (Token.read_of_lt (by revert op; decide) tail) (.inr mem) rest

/-- Data pushes. -/
theorem DataPushes.simple {tokens : List Token} (seq : DataPushes code tokens) :
    SimpleScript tokens.length code := by
  induction tokens generalizing code with
  | nil => exact seq.nil_iff.mpr rfl ▸ .done
  | cons token tokens ih =>
    cases code with
    | nil => exact absurd (seq.nil_iff.mp rfl) (by simp)
    | cons op rest =>
      obtain ⟨head, after, more, eq, read, push, _, next⟩ := seq.read
      obtain ⟨-, rfl⟩ := List.cons.inj eq
      exact .token read (.inl push) (ih next)

/-- An output that pays to a key. -/
theorem KeyScript.simple {key : Token} (lock : KeyScript code key) : SimpleScript 2 code := by
  have push := lock.2.2.1
  obtain ⟨tail, rfl, read⟩ := lock.read
  exact .token read (.inl push) (SimpleScript.done.opcode (n := 0) (by decide))

/-- An output that pays to a key hash. -/
theorem keyHashScript_simple (size : data.length = 20) :
    SimpleScript 5 (payToPubKeyHashScript data) :=
  ((((SimpleScript.done.opcode (n := 0) (op := 0xac) (by decide)).opcode (op := 0x88)
    (by decide)).push (by omega)).opcode (op := 0xa9) (by decide)).opcode (op := 0x76) (by decide)

/-- An output that pays to a script hash. -/
theorem scriptHashScript_simple (size : data.length = 20) :
    SimpleScript 3 (payToScriptHashScript data) := by
  have := ((SimpleScript.done.opcode (n := 0) (op := 0x87) (by decide)).push (data := data)
    (by omega)).opcode (op := 0xa9) (by decide)
  rw [pushEncoding, ite_eq_left (by omega), size] at this
  exact this

end BtcLean.Impl.ISA.Spend
