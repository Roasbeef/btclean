import BtcLean.Impl.ISA.LoopVerdict
import BtcLean.Script.SigOps.Count
import BtcLean.Script.Spend.MultisigScript

/-!
  # The redeem script and the last push of a P2SH input

  btcd looks for the redeem script in the bytes of the input script. It takes the
  data of the last token. The Script rule takes the top item of the stack that
  the input script leaves. The two differ if the last opcode pushes a small
  number, because such an opcode has no data.

  Checked claim:
  * For an input script with only pushes, both ways find the same witness
    program, or none.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Script
open BtcLean.Script.Interpreter

variable {ctx : Context} {s s' : ExecState} {t : Token} {n : Nat} {sig : List UInt8}
  {flags : Flags} {checker : SignatureChecker} {stack : List (List UInt8)}

/-- An item of at most one byte is no witness program. -/
private theorem short_plain {item : List UInt8} (short : item.length ≤ 1) :
    witnessProgram? item = none := by
  match item, short with
  | [], _ => rfl
  | [_], _ => rfl

/-- A push that succeeds leaves the data of its token, or a small number for a
token without data. -/
private theorem step_top (small : t.opcode.toNat ≤ 0x60)
    (none : 0x4e < t.opcode.toNat → t.data = [])
    (idle : s.conditions = []) (ok : step ctx t n s = .ok s') :
    s'.conditions = [] ∧ ∃ x rest, s'.stack = x :: rest ∧
      witnessProgram? x = witnessProgram? t.data := by
  by_cases big : 520 < t.data.length
  · simp [step, dispatch, big, bind, Except.bind] at ok
  have count : countOpcode ctx t.opcode s = .ok s := by
    simp [countOpcode, show ¬ 0x60 < t.opcode.toNat by omega]
  have pushes {x : List UInt8} (eq : checkStackSize (Interpreter.push x s) = .ok s')
      (same : witnessProgram? x = witnessProgram? t.data) :
      s'.conditions = [] ∧ ∃ x rest, s'.stack = x :: rest ∧
        witnessProgram? x = witnessProgram? t.data := by
    unfold checkStackSize at eq
    split at eq
    · cases eq
    · cases eq
      exact ⟨idle, x, s.stack, rfl, same⟩
  have unfolded : step ctx t n s = execute ctx t.data n (Opcode.ofByte t.opcode) s >>=
      checkStackSize := by
    have usable : (Opcode.ofByte t.opcode).isDisabled = false := by
      rw [← Bool.not_eq_true, Opcode.ofByte_isDisabled]
      intro mem
      simp only [Opcode.disabledBytes, List.mem_cons, List.not_mem_nil, or_false] at mem
      omega
    simp [step, dispatch, big, count, usable, idle, bind, Except.bind]
  rw [unfolded] at ok
  by_cases low : t.opcode.toNat ≤ 0x4e
  · rw [Interpreter.Opcode.ofByte_of_le low] at ok
    exact pushes ok rfl
  · rw [none (by omega)]
    have tiny {v : Int} (le : (ScriptNum.encode v).length ≤ 1) :
        witnessProgram? (ScriptNum.encode v) = witnessProgram? t.data := by
      rw [none (by omega), short_plain le]
      rfl
    rw [none (by omega)] at ok pushes tiny
    rcases (by omega : t.opcode.toNat = 0x4f ∨ t.opcode.toNat = 0x50 ∨ 0x51 ≤ t.opcode.toNat) with
      eq | eq | lo
    · have : Opcode.ofByte t.opcode = .pushNumber (-1) := by simp [Opcode.ofByte, eq]
      rw [this] at ok
      exact pushes ok (tiny (by decide +kernel))
    · have : Opcode.ofByte t.opcode = .invalid := by simp [Opcode.ofByte, eq]
      rw [this] at ok
      cases ok
    · rw [Opcode.ofByte_of_smallNumber lo small] at ok
      refine pushes ok (tiny ?_)
      generalize t.opcode.toNat = k at lo small
      interval_cases k <;> decide +kernel

/-- The top item after a script with only pushes, and the data of its last token,
hold the same witness program. -/
private theorem run_top (sig : List UInt8) : ∀ (t : Token) (s : ExecState),
    isPushOnly sig = true → s.conditions = [] →
    (∀ x rest, s.stack = x :: rest → witnessProgram? x = witnessProgram? t.data) →
    run ctx sig s = .ok s' → ∀ x rest, s'.stack = x :: rest →
      witnessProgram? x = witnessProgram? ((Token.readAll sig).getLast?.getD t).data := by
  induction sig using isPushOnly.induct with
  | case1 =>
    intro t s _ idle before ok
    rw [run_nil, idle] at ok
    cases ok
    rw [Token.readAll]
    exact before
  | case2 op tail bad =>
    intro t s pushes
    rw [isPushOnly] at pushes
    split at pushes <;> simp_all
  | case3 op tail u rest read ih =>
    intro t s pushes idle before ok
    have both : op.toNat ≤ 0x60 ∧ isPushOnly rest = true := by
      rw [isPushOnly] at pushes
      split at pushes <;> simp_all
    have code := (Token.read_consumes read).1
    rw [run_cons_of_read _ read] at ok
    split at ok
    · cases ok
    · rename_i next eq
      obtain ⟨idle, x, below, top, same⟩ := step_top (by rw [code]; exact both.1) (fun high => by
        rw [Interpreter.Token.read_of_lt (by rwa [code] at high)] at read
        cases read
        rfl) idle eq
      rw [Token.readAll_of_read_some read, List.getLast?_cons, Option.getD_some]
      exact ih u next both.2 idle (fun y more eq => by
        rw [top] at eq
        cases eq
        exact same) ok

/-- btcd and the Script rule find the same witness program in a P2SH input. -/
theorem redeem_program (size : sig.length ≤ 10000) (push : isPushOnly sig = true)
    {redeem : List UInt8} (ok : eval flags .base checker 0 sig [] = .ok (redeem :: stack)) :
    witnessProgram? redeem =
      witnessProgram? ((Token.readAll sig).getLast?.getD ⟨0, []⟩).data := by
  rw [eval_run size []] at ok
  cases eq : run { (⟨flags, .base, checker, []⟩ : Context) with script := sig } sig
      (.initial [] 0) with
  | error e =>
    rw [eq] at ok
    cases ok
  | ok s =>
    rw [eq] at ok
    refine run_top sig ⟨0, []⟩ (.initial [] 0) push rfl nofun eq redeem stack ?_
    exact Except.ok.inj ok

end BtcLean.Impl.ISA.Loop
