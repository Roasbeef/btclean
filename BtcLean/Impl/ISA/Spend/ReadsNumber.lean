import BtcLean.Impl.ISA.Spend.Budgeted
import BtcLean.Impl.ISA.Spend.OpcodeRule

/-!
  # Scripts that never read a bad number

  An opcode that reads a stack element as a number fails on an element that
  is too long. Bitcoin Core reports this failure with a C++ exception, which
  the machine proofs exclude. This module names the opcodes that can fail in
  this way.

  Checked claims:
  * `handle_ne_number`: no other opcode fails in this way.
  * `eval_ne_invalidNumber`: a script without these opcodes never ends with
    this error.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

/-- The opcodes that read a stack element as a number. -/
def ReadsNumber : Opcode → Prop
  | .checkLockTimeVerify | .checkSequenceVerify | .pick | .roll | .oneAdd | .oneSub | .negate
  | .abs | .not | .zeroNotEqual | .add | .sub | .boolAnd | .boolOr | .numEqual _ | .numNotEqual
  | .lessThan | .greaterThan | .lessThanOrEqual | .greaterThanOrEqual | .min | .max | .within
  | .checkMultiSig _ | .checkSigAdd => True
  | _ => False

variable {c : Context} {t : Token} {n k : Nat} {s : ExecState} {op : UInt8} {o : Opcode}
  {data rest : List UInt8} {P : UInt8 → Prop} {cost : UInt8 → Nat}

private theorem conditional_ne {live : Bool} :
    conditional c o live s ≠ .error .invalidNumber := by
  unfold conditional
  aesop

private theorem checkSig_ne {verify : Bool} (old : c.sigVersion.isPreTapscript = true) :
    checkSig c verify s ≠ .error .invalidNumber := by
  unfold checkSig checkSignature checkSignatureEncoding
  cases version : c.sigVersion
  case tapscript =>
    rw [version] at old
    cases old
  all_goals aesop (add norm simp [bind, Except.bind])

/-- The other opcodes do not fail in this way. For a signature opcode this
is about the versions before Tapscript. -/
theorem execute_ne_number (old : Signing o → c.sigVersion.isPreTapscript = true)
    (plain : ¬ReadsNumber o) : execute c data n o s ≠ .error .invalidNumber := by
  cases o
  case checkSig verify => exact checkSig_ne (old trivial)
  case opIf | verIf | opElse | endIf =>
    simp only [execute]
    exact conditional_ne
  all_goals
    first
    | exact absurd trivial plain
    | (simp only [execute, applyShuffle, equal, hashTop, verifyTop]
       aesop)

/-- The other opcodes do not fail in this way, before Tapscript. -/
theorem execute_ne_invalidNumber (old : c.sigVersion.isPreTapscript = true)
    (plain : ¬ReadsNumber o) : execute c data n o s ≠ .error .invalidNumber :=
  execute_ne_number (fun _ => old) plain

/-- The same in a branch that may not run. -/
theorem handle_ne_number (old : Signing (Opcode.ofByte op) → c.sigVersion.isPreTapscript = true)
    (plain : ¬ReadsNumber (Opcode.ofByte op)) :
    handle c op data n s ≠ .error .invalidNumber := by
  unfold handle
  split
  · exact execute_ne_number old plain
  · exact conditional_ne

/-- Before Tapscript OP_CHECKSIGADD reads no number. -/
theorem handle_checkSigAdd_ne (old : c.sigVersion.isPreTapscript = true) :
    handle c 0xba data n s ≠ .error .invalidNumber := by
  unfold handle
  split
  · change checkSigAdd c s ≠ _
    rw [checkSigAdd, ite_eq_left (by rintro eq; rw [eq] at old; cases old)]
    simp
  · exact conditional_ne

/-- A step fails in this way only if the opcode does. -/
theorem step_ne_invalidNumber (old : c.sigVersion.isPreTapscript = true)
    (plain : ¬ReadsNumber (Opcode.ofByte t.opcode)) : step c t n s ≠ .error .invalidNumber := by
  intro bad
  unfold step at bad
  cases ran : dispatch c t n s with
  | ok s' =>
    rw [ran] at bad
    change checkStackSize s' = _ at bad
    unfold checkStackSize at bad
    split at bad <;> cases bad
  | error e =>
    rw [ran] at bad
    obtain rfl : e = .invalidNumber := Except.error.inj bad
    unfold dispatch at ran
    split at ran
    · cases ran
    cases counted : countOpcode c t.opcode s with
    | error e =>
      rw [counted] at ran
      cases ran
      unfold countOpcode at counted
      split at counted
      · split at counted <;> cases counted
      · cases counted
    | ok s' =>
      rw [counted] at ran
      change (if (Opcode.ofByte t.opcode).isDisabled = true then _ else _) = _ at ran
      split at ran
      · cases ran
      split at ran
      · exact execute_ne_invalidNumber old plain ran
      split at ran
      · exact conditional_ne ran
      · cases ran

/-- Neither does the loop on a script without such opcodes. -/
theorem run_ne_invalidNumber (old : c.sigVersion.isPreTapscript = true)
    (plain : ∀ op, P op → ¬ReadsNumber (Opcode.ofByte op)) (covered : Budgeted P cost k rest)
    (s : ExecState) : run c rest s ≠ .error .invalidNumber := by
  induction covered using Budgeted.rule generalizing s with
  | done =>
    rw [run_nil]
    aesop
  | broken read =>
    rw [run_cons_of_read_none s read]
    simp
  | token read known _ ih =>
    obtain ⟨rfl, -⟩ := Token.read_consumes read
    rw [run_cons_of_read s read]
    intro bad
    split at bad
    · rename_i failed
      cases bad
      exact step_ne_invalidNumber old (plain _ known) failed
    · exact ih _ bad

/-- A script without opcodes that read numbers never ends with the error for
a bad number. -/
theorem eval_ne_invalidNumber {flags : Flags} {version : SigVersion} {checker : SignatureChecker}
    {weight : Int} {stack : List (List UInt8)} (old : version.isPreTapscript = true)
    (plain : ∀ op, P op → ¬ReadsNumber (Opcode.ofByte op)) (covered : Budgeted P cost k rest) :
    Script.eval flags version checker weight rest stack ≠ .error .invalidNumber := by
  unfold Script.eval Script.evalState
  have := run_ne_invalidNumber (c := ⟨flags, version, checker, rest⟩) old plain covered
    (.initial stack weight)
  split
  · simp [Except.map]
  · intro bad
    cases ran : run ⟨flags, version, checker, rest⟩ rest (.initial stack weight) with
    | ok s => rw [ran] at bad; cases bad
    | error e =>
      rw [ran] at bad
      cases bad
      exact this ran

/-- The single-key templates have no such opcodes. -/
theorem SimpleOpcode.not_readsNumber (simple : SimpleOpcode op) :
    ¬ReadsNumber (Opcode.ofByte op) := by
  rcases simple with push | named
  · rw [Opcode.ofByte_of_le push]
    exact id
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at named
    rcases named with rfl | rfl | rfl | rfl | rfl <;> exact id

end BtcLean.Impl.ISA.Spend
