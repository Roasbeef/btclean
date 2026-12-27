import BtcLean.Impl.ISA.LoopStepped

/-!
  # The first opcode of a script that starts with too many items

  The Script rule checks the number of the items only after an opcode. A
  witness script can start with more than 1,000 items, and it goes on if its
  first opcode removes enough of them. This module does not depend on the
  architecture.

  Checked claims:
  * An opcode that needs a new row leaves at least as many items as it found.
  * So such an opcode is an error of the rule if there are too many items.
  * After one opcode the state is within the limit, or the script has failed.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Script (Context ExecState Opcode ScriptError Token)
open BtcLean.Script.Interpreter (dispatch execute step)

variable {ctx : Context} {op : UInt8} {data : List UInt8} {next : Nat} {st new : ExecState}

/-- The opcodes that need a new row. -/
theorem adds_cases (add : adds op ≠ 0) :
    (∃ n, Opcode.ofByte op = .pushNumber n) ∨ Opcode.ofByte op ∈
      [.pushData, .twoDup, .threeDup, .twoOver, .ifDup, .depth, .dup, .over, .tuck, .size] := by
  have all : ∀ n < 256, adds (UInt8.ofNat n) ≠ 0 → n = 0x4f ∨ (0x51 ≤ n ∧ n ≤ 0x60) ∨
      Opcode.ofByte (UInt8.ofNat n) ∈
        [.pushData, .twoDup, .threeDup, .twoOver, .ifDup, .depth, .dup, .over, .tuck, .size] := by
    decide +kernel
  have := all op.toNat op.toNat_lt
  rw [UInt8.ofNat_toNat] at this
  rcases this add with low | ⟨low, high⟩ | named
  · exact .inl ⟨-1, by unfold Opcode.ofByte; simp [low]⟩
  · refine .inl ⟨(op.toNat : Int) - 0x50, ?_⟩
    unfold Opcode.ofByte
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left high]
  exact .inr named

/-- Such an opcode leaves at least as many items as it found. -/
theorem execute_adds (add : adds op ≠ 0)
    (ok : execute ctx data next (Opcode.ofByte op) st = .ok new) :
    st.stack.length + st.altStack.length ≤ new.stack.length + new.altStack.length := by
  rcases adds_cases add with ⟨n, eq⟩ | named
  · rw [eq] at ok
    cases ok
    simp only [Script.Interpreter.push, List.length_cons]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at named
    rcases st with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩⟩ <;>
      rcases named with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq <;> rw [eq] at ok <;>
      simp only [execute, Script.Interpreter.applyShuffle, Script.Interpreter.shuffle,
        Script.Interpreter.push, Except.ok.injEq, reduceCtorEq] at ok <;>
      subst ok <;> (try split) <;> simp only [List.length_cons, List.length_nil] <;> omega

/-- With too many items such an opcode is an error of the step. -/
theorem step_adds {t : Token} (add : adds t.opcode ≠ 0) (on : st.conditions.all id = true)
    (many : 1000 < st.stack.length + st.altStack.length) :
    ∃ e, step ctx t next st = .error e := by
  cases ran : dispatch ctx t next st with
  | error e => exact ⟨e, by rw [step, ran]; rfl⟩
  | ok new =>
    refine ⟨.stackSize, ?_⟩
    have more : st.stack.length + st.altStack.length ≤ new.stack.length + new.altStack.length := by
      unfold dispatch at ran
      split at ran
      · cases ran
      simp only [bind, Except.bind] at ran
      split at ran
      · cases ran
      rename_i counted eq
      have same : counted.stack = st.stack ∧ counted.altStack = st.altStack ∧
          counted.conditions = st.conditions := by
        unfold Script.Interpreter.countOpcode at eq
        split at eq
        · split at eq <;> cases eq
          exact ⟨rfl, rfl, rfl⟩
        cases eq
        exact ⟨rfl, rfl, rfl⟩
      split at ran
      · cases ran
      rw [same.2.2, on] at ran
      have := execute_adds add ran
      rwa [same.1, same.2.1] at this
    rw [step, ran]
    exact ite_eq_left (by omega)

/-- A step that succeeds leaves the two stacks within the limit. -/
theorem step_small {t : Token} (ok : step ctx t next st = .ok new) :
    new.stack.length + new.altStack.length ≤ 1000 := by
  rw [step] at ok
  cases ran : dispatch ctx t next st with
  | error e =>
    rw [ran] at ok
    cases ok
  | ok mid =>
    rw [ran] at ok
    change Script.Interpreter.checkStackSize mid = _ at ok
    unfold Script.Interpreter.checkStackSize at ok
    split at ok
    · cases ok
    cases ok
    dsimp only
    omega

end BtcLean.Impl.ISA.Loop
