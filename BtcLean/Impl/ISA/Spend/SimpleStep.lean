import BtcLean.Impl.ISA.Spend.SimpleScript

/-!
  # One simple opcode on the stack

  The machine proofs handle one opcode at a time. Each handler reads the
  stack and either replaces it or stops with an error. This module states
  that effect as a small function and shows that the interpreter agrees.

  Checked claims:
  * `step_simple`: a step of the interpreter is the size check, the opcode
    count and then this function.
  * `run_simple`: running the rest of a script follows one such step.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

/-- The effect of a simple opcode on the stack, top element first. `check`
answers the signature check for a signature and a key. -/
def simpleEffect (check : List UInt8 → List UInt8 → Except ScriptError Bool) (op : UInt8)
    (data : List UInt8) (stack : List (List UInt8)) : Except ScriptError (List (List UInt8)) :=
  if op.toNat ≤ 0x4e then .ok (data :: stack)
  else if op = 0x76 then
    match stack with
    | top :: rest => .ok (top :: top :: rest)
    | [] => .error .invalidStackOperation
  else if op = 0xa9 then
    match stack with
    | top :: rest => .ok (Hash160.hash160 top :: rest)
    | [] => .error .invalidStackOperation
  else if op = 0x87 then
    match stack with
    | top :: second :: rest => .ok (encodeBool (decide (second = top)) :: rest)
    | _ => .error .invalidStackOperation
  else if op = 0x88 then
    match stack with
    | top :: second :: rest => if second = top then .ok rest else .error .equalVerify
    | _ => .error .invalidStackOperation
  else
    match stack with
    | key :: signature :: rest => (check signature key).map fun ok => encodeBool ok :: rest
    | _ => .error .invalidStackOperation

/-- The number of nonpush opcodes after a simple opcode. -/
def nextCount (op : UInt8) (count : Nat) : Nat := if op.toNat ≤ 0x4e then count else count + 1

variable {c : Context} {sc : SpendChecker} {t : Token} {n count position : Nat} {weight : Int}
  {stack : List (List UInt8)}

/-- Without a code separator the script code is the whole script. -/
theorem scriptCode_simple : scriptCode c (simpleState stack count position weight) = c.script := rfl

/-- One simple step of the interpreter. -/
theorem step_simple (simple : SimpleOpcode t.opcode) (few : stack.length < 1000)
    (counted : count ≤ 201)
    (old : c.sigVersion.isPreTapscript = true)
    (checker : c.checker = sc.signatureChecker none none) :
    step c t n (simpleState stack count position weight) =
      if 520 < t.data.length then .error .pushSize
      else if 201 < nextCount t.opcode count then .error .opCount
      else (simpleEffect (checkSigAnswerBy c.flags sc c.sigVersion c.script) t.opcode t.data
        stack).map fun rows =>
          simpleState rows (nextCount t.opcode count) (position + 1) weight := by
  by_cases long : 520 < t.data.length
  · rw [ite_eq_left long, step_long long]
  rw [ite_eq_right long]
  by_cases push : t.opcode.toNat ≤ 0x4e
  · rw [step_data push (not_lt.mp long) few]
    simp only [nextCount, ite_eq_left push, simpleEffect, ite_eq_right (not_lt.mpr counted)]
    rfl
  have named := simple.resolve_left push
  simp only [nextCount, ite_eq_right push]
  by_cases many : 201 ≤ count
  · rw [step_excess named (not_lt.mp long) old many, ite_eq_left (by omega)]
  rw [step_named named (not_lt.mp long) old (not_le.mp many), ite_eq_right (by omega)]
  have sized {rows : List (List UInt8)} (fit : rows.length ≤ 1000) :
      checkStackSize (simpleState rows (count + 1) position weight) =
        .ok (simpleState rows (count + 1) (position + 1) weight) := checkStackSize_simple fit
  have ecdsa : c.sigVersion ≠ .tapscript := by
    intro h
    rw [h] at old
    cases old
  simp only [List.mem_cons, List.not_mem_nil, or_false] at named
  rcases named with h | h | h | h | h
  · rw [h]
    change (applyShuffle .dup _).bind _ = _
    cases stack with
    | nil => rfl
    | cons top rest => exact sized (by simp only [List.length_cons] at few ⊢; omega)
  · rw [h]
    change (hashTop Hash160.hash160 _).bind _ = _
    cases stack with
    | nil => rfl
    | cons top rest => exact sized (by simp only [List.length_cons] at few ⊢; omega)
  · rw [h]
    change (equal false _).bind _ = _
    match stack with
    | [] | [_] => rfl
    | top :: second :: rest => exact sized (by simp only [List.length_cons] at few ⊢; omega)
  · rw [h]
    change (equal true _).bind _ = _
    match stack with
    | [] | [_] => rfl
    | top :: second :: rest =>
      by_cases same : second = top
      · have fit := sized (rows := rest) (by simp only [List.length_cons] at few; omega)
        simpa [equal, simpleState, simpleEffect, same, Except.bind, Except.map] using fit
      · simp [equal, simpleState, simpleEffect, same, Except.bind, Except.map]
  · rw [h]
    change (checkSig c false _).bind _ = _
    match stack with
    | [] | [_] => rfl
    | key :: signature :: rest =>
      rw [checkSig_answerBy c _ checker ecdsa rfl, scriptCode_simple]
      change _ = Except.map _
        ((checkSigAnswerBy c.flags sc c.sigVersion c.script signature key).map _)
      cases checkSigAnswerBy c.flags sc c.sigVersion c.script signature key with
      | error e => rfl
      | ok bit => exact sized (by simp only [List.length_cons] at few ⊢; omega)

/-- An opcode adds at most one element. -/
theorem simpleEffect_length {check : List UInt8 → List UInt8 → Except ScriptError Bool}
    {op : UInt8} {data : List UInt8} {rows : List (List UInt8)}
    (done : simpleEffect check op data stack = .ok rows) : rows.length ≤ stack.length + 1 := by
  unfold simpleEffect at done
  split_ifs at done
  case neg =>
    split at done
    · rename_i key signature rest
      cases bit : check signature key <;> rw [bit] at done <;> cases done
      simp
    · cases done
  all_goals
    try split at done
    all_goals try split_ifs at done
    all_goals cases done
    all_goals simp only [List.length_cons]; omega

/-- Elements of at most 520 bytes stay that small. -/
theorem simpleEffect_small {check : List UInt8 → List UInt8 → Except ScriptError Bool}
    {op : UInt8} {data : List UInt8} {rows : List (List UInt8)}
    (done : simpleEffect check op data stack = .ok rows) (short : data.length ≤ 520)
    (small : ∀ row ∈ stack, row.length ≤ 520) : ∀ row ∈ rows, row.length ≤ 520 := by
  have bit : ∀ b : Bool, (encodeBool b).length ≤ 520 := by decide
  unfold simpleEffect at done
  split_ifs at done
  case neg =>
    split at done
    · rename_i key signature rest
      cases b : check signature key <;> rw [b] at done <;> cases done
      simp_all only [List.mem_cons, forall_eq_or_imp, implies_true, and_self]
    · cases done
  all_goals
    try split at done
    all_goals try split_ifs at done
    all_goals cases done
    all_goals simp_all only [List.mem_cons, forall_eq_or_imp, implies_true, and_self,
      Hash160.hash160_length, Nat.reduceLeDiff]

/-- Running a script from one simple token follows its effect. -/
theorem run_simple {op : UInt8} {tail after : List UInt8}
    (read : Token.read op tail = some (t, after)) (simple : SimpleOpcode op)
    (few : stack.length < 1000) (counted : count ≤ 201)
    (old : c.sigVersion.isPreTapscript = true)
    (checker : c.checker = sc.signatureChecker none none) :
    run c (op :: tail) (simpleState stack count position weight) =
      if 520 < t.data.length then .error .pushSize
      else if 201 < nextCount op count then .error .opCount
      else (simpleEffect (checkSigAnswerBy c.flags sc c.sigVersion c.script) op t.data stack).bind
        fun rows => run c after
          (simpleState rows (nextCount op count) (position + 1) weight) := by
  have same : t.opcode = op := (Token.read_consumes read).1
  rw [run_cons_of_read _ read, step_simple (sc := sc) (same.symm ▸ simple) few counted old
    checker, same]
  split_ifs
  · rfl
  · rfl
  · cases simpleEffect (checkSigAnswerBy c.flags sc c.sigVersion c.script) op t.data stack <;> rfl

end BtcLean.Impl.ISA.Spend
