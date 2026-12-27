import BtcLean.Impl.ISA.LoopAdds
import BtcLean.Impl.ISA.LoopStepped

/-!
  # The rule for a push with more than 1,000 items

  A witness script can start with more than 1,000 items, and the rule counts
  them only after an opcode. So the first opcode has to remove items.

  Checked claims:
  * An opcode that can add an item removes none.
  * So a step with such an opcode fails if there are too many items before it.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Script (Context ExecState Opcode ScriptError Token)
open BtcLean.Script.Interpreter (applyShuffle countOpcode dispatch execute push shuffle
  step)

/-- The opcodes that can add an item. -/
private def grows : Opcode → Bool
  | .pushData | .pushNumber _ | .twoDup | .threeDup | .twoOver | .ifDup | .dup | .over | .tuck
  | .depth | .size => true
  | _ => false

private theorem grows_byte : ∀ i : Fin 256,
    adds (UInt8.ofNat i) = 0 ∨ grows (Opcode.ofByte (UInt8.ofNat i)) = true := by decide +kernel

private theorem shuffle_grows {op : Opcode} {xs ys : List (List UInt8)} (kind : grows op = true)
    (ok : shuffle op xs = some ys) : xs.length ≤ ys.length := by
  cases op <;> try cases kind
  all_goals
    unfold shuffle at ok
    split at ok
  all_goals first | (cases ok; done) | obtain rfl := Option.some.inj ok
  all_goals first
    | contradiction
    | (simp only [List.length_cons]; omega)
    | (split <;> simp only [List.length_cons] <;> omega)

/-- An opcode that can add an item removes none. -/
theorem crowded_execute {ctx : Context} {data : List UInt8} {next : Nat} {op : UInt8}
    {st new : ExecState} (some' : adds op ≠ 0)
    (ok : execute ctx data next (Opcode.ofByte op) st = .ok new) :
    st.stack.length ≤ new.stack.length := by
  have kind := (grows_byte ⟨op.toNat, op.toNat_lt⟩).resolve_left (by rwa [UInt8.ofNat_toNat])
  rw [UInt8.ofNat_toNat] at kind
  generalize Opcode.ofByte op = code at kind ok
  have moved (ok : applyShuffle code st = .ok new) : st.stack.length ≤ new.stack.length := by
    unfold applyShuffle at ok
    split at ok
    · next eq =>
        cases ok
        exact shuffle_grows kind eq
    · cases ok
  cases code <;> try cases kind
  all_goals
    simp only [execute] at ok
    first
    | exact moved ok
    | (cases ok; simp [push])
    | (split at ok <;> first | (cases ok; simp_all [push]) | cases ok)

/-- The same with the checks before the opcode. -/
theorem crowded_fetch {ctx : Context} {v : Visit} {new : ExecState} (some' : adds v.op ≠ 0)
    (none : v.st.conditions = []) (ok : fetchRule ctx v = .ok new) :
    v.st.stack.length ≤ new.stack.length := by
  have run : v.st.conditions.all id = true := by rw [none]; rfl
  by_cases long : 520 < v.data.bytes.length
  · obtain ⟨e, bad⟩ := fetch_long (ctx := ctx) long
    rw [bad] at ok
    cases ok
  by_cases off : (Opcode.ofByte v.op).isDisabled = true
  · unfold fetchRule dispatch at ok
    simp only [long, off, ↓reduceIte] at ok
    cases counted : countOpcode ctx v.op v.st <;> rw [counted] at ok <;> cases ok
  unfold fetchRule dispatch countOpcode at ok
  simp only [long, off, ↓reduceIte, Bool.false_eq_true] at ok
  split at ok
  · split at ok
    · cases ok
    · simp only [bind, Except.bind, run, ↓reduceIte] at ok
      exact crowded_execute (st := { v.st with opCount := v.st.opCount + 1 }) some' ok
  · simp only [bind, Except.bind, run, ↓reduceIte] at ok
    exact crowded_execute some' ok

/-- A step with an opcode that can add an item fails if there are too many items. -/
theorem crowded_step {j : Job} {w : Turn} {k : Nat} {t : Token} (some' : adds t.opcode ≠ 0)
    (none : w.st.conditions = []) (many : 1000 < w.st.stack.length) :
    ∃ e, step j.ctx t (w.pos + t.byteSize) w.st = .error e := by
  cases res : fetchRule j.ctx (w.fetched j k t) with
  | error e => exact ⟨e, step_error res⟩
  | ok new =>
    have := crowded_fetch (v := w.fetched j k t) some' none res
    exact ⟨_, step_large res (lt_of_lt_of_le many (this.trans (Nat.le_add_right _ _)))⟩

end BtcLean.Impl.ISA.Loop
