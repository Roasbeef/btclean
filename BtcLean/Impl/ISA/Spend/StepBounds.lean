import BtcLean.Impl.ISA.Spend.OpcodeRule

/-!
  # Bounds that every step of the interpreter keeps

  The machine keeps the opcode count and the number of open conditionals in
  words of 32 bits. The proofs need bounds on both. Nothing here depends on
  the processor.

  Checked claims:
  * `step_bounds`: a successful step before Tapscript keeps the opcode count
    at most 201, opens at most one conditional, counts one position and
    leaves at most 1000 elements on both stacks.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {c : Context} {t : Token} {n : Nat} {s s' : ExecState} {op : UInt8} {data : List UInt8}

private theorem unary_count {f : Int → Int} (h : unary f s = .ok s') :
    s'.opCount = s.opCount := by
  unfold unary at h; aesop (add norm simp [bind, Except.bind])

private theorem binary_count {f : Int → Int → Int} (h : binary f s = .ok s') :
    s'.opCount = s.opCount := by
  unfold binary at h; aesop (add norm simp [bind, Except.bind])

private theorem within_count (h : within s = .ok s') : s'.opCount = s.opCount := by
  unfold within at h; aesop (add norm simp [bind, Except.bind])

private theorem pick_count {roll : Bool} (h : pickOrRoll roll s = .ok s') :
    s'.opCount = s.opCount := by
  unfold pickOrRoll at h; aesop (add norm simp [bind, Except.bind])

private theorem verify_count {e : ScriptError} (h : verifyTop e s = .ok s') :
    s'.opCount = s.opCount := by
  unfold verifyTop at h; aesop

private theorem multisig_count {verify : Bool} (h : checkMultiSig c verify s = .ok s') :
    s'.opCount ≤ 201 := by
  unfold checkMultiSig at h; aesop (add norm simp [bind, Except.bind])

private theorem signature_count {sig key : List UInt8} {r : Bool × ExecState}
    (h : checkSignature c s sig key = .ok r) : r.2.opCount = s.opCount := by
  unfold checkSignature at h
  aesop (add norm simp [bind, Except.bind, checkSignatureEncoding])

private theorem checkSig_count {verify : Bool} (h : checkSig c verify s = .ok s') :
    s'.opCount = s.opCount := by
  unfold checkSig at h
  split at h
  · obtain ⟨⟨bit, s1⟩, answer, done⟩ := bind_eq_ok.mp h
    have := signature_count answer
    clear h
    aesop
  · cases h

private theorem conditional_count {o : Opcode} {live : Bool} (h : conditional c o live s = .ok s') :
    s'.opCount = s.opCount := by
  unfold conditional at h; aesop

private theorem conditional_depth {o : Opcode} {live : Bool} (h : conditional c o live s = .ok s') :
    s'.conditions.length ≤ s.conditions.length + 1 := by
  unfold conditional at h; aesop (add safe (by omega))

private theorem execute_count {o : Opcode} (old : c.sigVersion.isPreTapscript = true)
    (counted : s.opCount ≤ 201) (h : execute c data n o s = .ok s') : s'.opCount ≤ 201 := by
  cases o
  case checkMultiSig verify => exact multisig_count (by simpa only [execute] using h)
  case checkSigAdd =>
    simp only [execute, checkSigAdd] at h
    split at h
    · cases h
    · rename_i other
      have : c.sigVersion = .tapscript := not_not.mp other
      rw [this] at old
      cases old
  case numEqual verify =>
    simp only [execute] at h
    obtain ⟨s1, first, h⟩ := bind_eq_ok.mp h
    have one := binary_count first
    split at h
    · have two := verify_count h
      omega
    · cases h
      omega
  all_goals
    refine le_of_eq_of_le ?_ counted
    simp only [execute, checkLockTimeVerify, checkSequenceVerify, applyShuffle, equal,
      hashTop] at h
    first
    | exact unary_count h
    | exact binary_count h
    | exact within_count h
    | exact pick_count h
    | exact verify_count h
    | exact checkSig_count h
    | exact conditional_count h
    | (repeat' first
        | (cases h; done)
        | (cases h; rfl)
        | split at h)

private theorem execute_depth {o : Opcode} (old : c.sigVersion.isPreTapscript = true)
    (h : execute c data n o s = .ok s') : s'.conditions.length ≤ s.conditions.length + 1 := by
  by_cases special : Special o
  · cases o <;> try exact special.elim
    all_goals simp only [execute] at h
    case opIf | verIf | opElse | endIf => exact conditional_depth h
    all_goals
      repeat' first
        | (cases h; done)
        | (cases h; exact Nat.le_succ _)
        | split at h
  · rw [execute_plain old special h]
    exact Nat.le_succ _

/-- A successful step counts the opcode, runs the handler or skips it, and
counts the position. -/
private theorem step_inv (old : c.sigVersion.isPreTapscript = true) (counted : s.opCount ≤ 201)
    (done : step c t n s = .ok s') : ∃ m s1, m ≤ 201 ∧
      (handle c t.opcode t.data n { s with opCount := m } = .ok s1 ∨
        s1 = { s with opCount := m }) ∧
      s' = { s1 with opcodePosition := s1.opcodePosition + 1 } := by
  have finish {s1 : ExecState} (last : checkStackSize s1 = .ok s') :
      s' = { s1 with opcodePosition := s1.opcodePosition + 1 } := by
    unfold checkStackSize at last
    split at last <;> cases last
    rfl
  rw [step_eq old counted] at done
  split at done
  · cases done
  split at done
  · cases done
  rename_i few
  split at done
  · cases done
  split at done
  · obtain ⟨s1, first, last⟩ := bind_eq_ok.mp done
    exact ⟨_, s1, not_lt.mp few, .inl first, finish last⟩
  · exact ⟨_, _, not_lt.mp few, .inr rfl, finish done⟩

/-- A successful step before Tapscript keeps the bounds that the machine
needs. -/
theorem step_bounds (old : c.sigVersion.isPreTapscript = true) (counted : s.opCount ≤ 201)
    (done : step c t n s = .ok s') :
    s'.opCount ≤ 201 ∧ s'.conditions.length ≤ s.conditions.length + 1 ∧
      s'.opcodePosition = s.opcodePosition + 1 ∧
      s'.stack.length + s'.altStack.length ≤ 1000 := by
  have few := step_stackCount_le done
  have position := step_pos done
  obtain ⟨m, s1, small, first | rfl, rfl⟩ := step_inv old counted done
  · unfold handle at first
    split at first
    · exact ⟨(execute_count old small first :), (execute_depth old first :), position, few⟩
    · exact ⟨(conditional_count first).trans_le small, (conditional_depth first :),
        position, few⟩
  · exact ⟨small, Nat.le_succ _, position, few⟩

end BtcLean.Impl.ISA.Spend
