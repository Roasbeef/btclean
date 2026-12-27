import BtcLean.Impl.ISA.Spend.CheckSigBy
import BtcLean.Impl.ISA.Spend.CheckSigRule
import BtcLean.Script.Interpreter.Properties

/-!
  # Scripts of the single-key templates

  P2PK, P2PKH and P2SH need only data pushes, OP_DUP, OP_HASH160, OP_EQUAL,
  OP_EQUALVERIFY and OP_CHECKSIG. A script made of these opcodes never opens
  a conditional, uses the alternative stack or moves the start of the script
  code. The interpreter's state is then the stack and two counters.

  Checked claims:
  * The rule for each of these opcodes as one step on that smaller state.
  * A nonpush opcode after 201 others stops with OP_COUNT.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

/-- A data push, OP_DUP, OP_HASH160, OP_EQUAL, OP_EQUALVERIFY or OP_CHECKSIG. -/
def SimpleOpcode (op : UInt8) : Prop :=
  op.toNat ≤ 0x4e ∨ op ∈ ([0x76, 0xa9, 0x87, 0x88, 0xac] : List UInt8)

/-- The interpreter reads at most `n` tokens from these bytes, and each has
one of the simple opcodes. The bytes may end in a truncated push. -/
def SimpleScript : Nat → List UInt8 → Prop
  | _, [] => True
  | 0, _ :: _ => False
  | n + 1, op :: tail => ∀ t after, Token.read op tail = some (t, after) →
      SimpleOpcode op ∧ SimpleScript n after

namespace SimpleScript

/-- The end of the script. -/
theorem done {n : Nat} : SimpleScript n [] := by cases n <;> trivial

/-- A truncated push. -/
theorem broken {n : Nat} {op : UInt8} {tail : List UInt8} (read : Token.read op tail = none) :
    SimpleScript (n + 1) (op :: tail) := fun _ _ other => by
  rw [read] at other
  cases other

/-- A complete token. -/
theorem token {n : Nat} {op : UInt8} {tail after : List UInt8} {t : Token}
    (read : Token.read op tail = some (t, after)) (simple : SimpleOpcode op)
    (rest : SimpleScript n after) : SimpleScript (n + 1) (op :: tail) := fun _ _ other => by
  rw [read] at other
  cases other
  exact ⟨simple, rest⟩

/-- Induction over the tokens of a simple script. -/
@[elab_as_elim]
theorem rule {motive : ∀ (n : Nat) (code : List UInt8), SimpleScript n code → Prop}
    (done : ∀ {n : Nat}, motive n [] .done)
    (broken : ∀ {n : Nat} {op : UInt8} {tail : List UInt8} (read : Token.read op tail = none),
      motive (n + 1) (op :: tail) (.broken read))
    (token : ∀ {n : Nat} {op : UInt8} {tail after : List UInt8} {t : Token}
      (read : Token.read op tail = some (t, after)) (simple : SimpleOpcode op)
      (rest : SimpleScript n after), motive n after rest →
      motive (n + 1) (op :: tail) (.token read simple rest))
    {n : Nat} {code : List UInt8} (h : SimpleScript n code) : motive n code h := by
  induction n generalizing code with
  | zero =>
    cases code with
    | nil => exact done
    | cons op tail => exact h.elim
  | succ n ih =>
    cases code with
    | nil => exact done
    | cons op tail =>
      cases read : Token.read op tail with
      | none => exact broken read
      | some pair =>
        obtain ⟨simple, rest⟩ := h pair.1 pair.2 read
        exact token read simple rest (ih rest)

end SimpleScript

/-- The interpreter's state without conditionals, alternative stack and code
separator. -/
def simpleState (stack : List (List UInt8)) (count position : Nat) (weight : Int) : ExecState :=
  ⟨stack, [], [], count, position, none, weight⟩

variable {c : Context} {sc : SpendChecker} {t : Token} {n count position : Nat} {weight : Int}
  {stack rest : List (List UInt8)} {top second : List UInt8}

private theorem named : ∀ op ∈ ([0x76, 0xa9, 0x87, 0x88, 0xac] : List UInt8),
    0x60 < op.toNat ∧ (Opcode.ofByte op).isDisabled = false := by decide

/-- A push of more than 520 bytes stops the script. -/
theorem step_long (long : 520 < t.data.length) :
    step c t n (simpleState stack count position weight) = .error .pushSize := by
  simp only [step, dispatch, ite_eq_left long]
  rfl

/-- A push adds its payload. -/
theorem step_data (push : t.opcode.toNat ≤ 0x4e) (short : t.data.length ≤ 520)
    (few : stack.length < 1000) :
    step c t n (simpleState stack count position weight) =
      .ok (simpleState (t.data :: stack) count (position + 1) weight) := by
  have kind := Opcode.ofByte_of_le push
  have small : ¬0x60 < t.opcode.toNat := by omega
  simp only [step, dispatch, ite_eq_right (not_lt.mpr short), countOpcode, small, decide_false,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte, kind, simpleState, Opcode.isDisabled,
    execute, Interpreter.push]
  exact ite_eq_right (by simp only [List.length_cons, List.length_nil]; omega)

/-- The 202nd nonpush opcode stops the script. -/
theorem step_excess (simple : t.opcode ∈ ([0x76, 0xa9, 0x87, 0x88, 0xac] : List UInt8))
    (short : t.data.length ≤ 520) (old : c.sigVersion.isPreTapscript = true) (many : 201 ≤ count) :
    step c t n (simpleState stack count position weight) = .error .opCount := by
  have big := (named _ simple).1
  simp only [step, dispatch, ite_eq_right (not_lt.mpr short), countOpcode, old, big, decide_true,
    Bool.and_self, ↓reduceIte, simpleState, show 201 < count + 1 by omega]
  rfl

/-- Any other nonpush opcode runs with the count raised by one. -/
theorem step_named (simple : t.opcode ∈ ([0x76, 0xa9, 0x87, 0x88, 0xac] : List UInt8))
    (short : t.data.length ≤ 520) (old : c.sigVersion.isPreTapscript = true) (few : count < 201) :
    step c t n (simpleState stack count position weight) =
      (execute c t.data n (Opcode.ofByte t.opcode)
        (simpleState stack (count + 1) position weight)).bind checkStackSize := by
  obtain ⟨big, live⟩ := named _ simple
  simp only [step, dispatch, ite_eq_right (not_lt.mpr short), countOpcode, old, big, decide_true,
    Bool.and_self, ↓reduceIte, simpleState, show ¬201 < count + 1 by omega, live,
    Bool.false_eq_true]
  rfl

/-- A small stack passes the size check. -/
theorem checkStackSize_simple (few : stack.length ≤ 1000) :
    checkStackSize (simpleState stack count position weight) =
      .ok (simpleState stack count (position + 1) weight) :=
  ite_eq_right (by simp only [simpleState, List.length_nil]; omega)

end BtcLean.Impl.ISA.Spend
