import BtcLean.Impl.ISA.Spend.OpcodeRule

/-!
  # Bounds that every step of the interpreter keeps

  The machine keeps the opcode count and the number of open conditionals in
  words of 32 bits. The proofs need bounds on both. Nothing here depends on
  the processor.

  Checked claims:
  * `step_bounds`: a successful step keeps the opcode count at most 201,
    opens at most one conditional, counts one position and leaves at most
    1000 elements on both stacks.
  * `step_weight`: a successful step does not raise the signature budget,
    and a budget that is not negative stays so.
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

private theorem checkSigAdd_count (h : checkSigAdd c s = .ok s') : s'.opCount = s.opCount := by
  unfold checkSigAdd at h
  split at h
  · cases h
  split at h
  · obtain ⟨v, -, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨bit, s1⟩, answer, done⟩ := bind_eq_ok.mp h
    have := signature_count answer
    cases done
    exact this
  · cases h

private theorem execute_count {o : Opcode}
    (counted : s.opCount ≤ 201) (h : execute c data n o s = .ok s') : s'.opCount ≤ 201 := by
  cases o
  case checkMultiSig verify => exact multisig_count (by simpa only [execute] using h)
  case checkSigAdd => exact (checkSigAdd_count (by simpa only [execute] using h)).trans_le counted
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

private theorem signature_depth {sig key : List UInt8} {r : Bool × ExecState}
    (h : checkSignature c s sig key = .ok r) : r.2.conditions = s.conditions := by
  unfold checkSignature at h
  aesop (add norm simp [bind, Except.bind, checkSignatureEncoding])

private theorem signing_depth {o : Opcode} (signing : Signing o)
    (h : execute c data n o s = .ok s') : s'.conditions = s.conditions := by
  cases o <;> try exact signing.elim
  case checkSig verify =>
    simp only [execute, checkSig] at h
    split at h
    · obtain ⟨⟨bit, s1⟩, answer, done⟩ := bind_eq_ok.mp h
      have := signature_depth answer
      clear h
      aesop
    · cases h
  case checkSigAdd =>
    simp only [execute, checkSigAdd] at h
    split at h
    · cases h
    split at h
    · obtain ⟨v, -, h⟩ := bind_eq_ok.mp h
      obtain ⟨⟨bit, s1⟩, answer, done⟩ := bind_eq_ok.mp h
      have := signature_depth answer
      cases done
      exact this
    · cases h

private theorem execute_depth {o : Opcode}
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
  by_cases signing : Signing o
  · rw [signing_depth signing h]
    exact Nat.le_succ _
  · rw [execute_only special (fun yes => (signing yes).elim) h]
    exact Nat.le_succ _

/-- A successful step counts the opcode, runs the handler or skips it, and
counts the position. -/
private theorem step_inv (counted : s.opCount ≤ 201)
    (done : step c t n s = .ok s') : ∃ m s1, m ≤ 201 ∧
      (handle c t.opcode t.data n { s with opCount := m } = .ok s1 ∨
        s1 = { s with opCount := m }) ∧
      s' = { s1 with opcodePosition := s1.opcodePosition + 1 } := by
  have finish {s1 : ExecState} (last : checkStackSize s1 = .ok s') :
      s' = { s1 with opcodePosition := s1.opcodePosition + 1 } := by
    unfold checkStackSize at last
    split at last <;> cases last
    rfl
  rw [step_any counted] at done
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

/-- A successful step keeps the bounds that the machine needs. -/
theorem step_bounds (counted : s.opCount ≤ 201) (done : step c t n s = .ok s') :
    s'.opCount ≤ 201 ∧ s'.conditions.length ≤ s.conditions.length + 1 ∧
      s'.opcodePosition = s.opcodePosition + 1 ∧
      s'.stack.length + s'.altStack.length ≤ 1000 := by
  have few := step_stackCount_le done
  have position := step_pos done
  obtain ⟨m, s1, small, first | rfl, rfl⟩ := step_inv counted done
  · unfold handle at first
    split at first
    · exact ⟨(execute_count small first :), (execute_depth first :), position, few⟩
    · exact ⟨(conditional_count first).trans_le small, (conditional_depth first :),
        position, few⟩
  · exact ⟨small, Nat.le_succ _, position, few⟩

/-- What a step may do to the budget. -/
private def Lighter (a b : Int) : Prop := b ≤ a ∧ (0 ≤ a → 0 ≤ b)

private theorem Lighter.same {a b : Int} (h : b = a) : Lighter a b :=
  ⟨h.le, fun pos => h.symm ▸ pos⟩

private theorem signature_weight {sig key : List UInt8} {r : Bool × ExecState}
    (h : checkSignature c s sig key = .ok r) :
    Lighter s.validationWeight r.2.validationWeight := by
  unfold checkSignature at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok.mp h
    cases h
    exact .same rfl
  · obtain ⟨_, -, h⟩ := bind_eq_ok.mp h
    cases h
    exact .same rfl
  · unfold Lighter
    cases empty : sig.isEmpty <;> simp only [empty, Bool.not_true, Bool.not_false, Bool.false_and,
      Bool.true_and, Bool.and_true, Bool.and_false, decide_eq_true_eq, Bool.false_eq_true,
      ↓reduceIte] at h
    · split at h
      · cases h
      rename_i enough
      split at h
      · cases h
      split at h
      · obtain ⟨_, -, h⟩ := bind_eq_ok.mp h
        cases h
        dsimp only
        omega
      · cases h
        dsimp only
        omega
    · split at h <;> cases h
      dsimp only
      omega

private theorem execute_weight {o : Opcode} (h : execute c data n o s = .ok s') :
    Lighter s.validationWeight s'.validationWeight := by
  by_cases signing : Signing o
  · cases o <;> try exact signing.elim
    case checkSig verify =>
      simp only [execute, checkSig] at h
      split at h
      · obtain ⟨⟨bit, s1⟩, answer, done⟩ := bind_eq_ok.mp h
        have := signature_weight answer
        clear h
        dsimp only at done
        split at done
        · split at done <;> cases done
          exact this
        · cases done
          exact this
      · cases h
    case checkSigAdd =>
      simp only [execute, checkSigAdd] at h
      split at h
      · cases h
      split at h
      · obtain ⟨v, -, h⟩ := bind_eq_ok.mp h
        obtain ⟨⟨bit, s1⟩, answer, done⟩ := bind_eq_ok.mp h
        have := signature_weight answer
        cases done
        exact this
      · cases h
  by_cases special : Special o
  · refine .same ?_
    cases o <;> try exact special.elim
    all_goals simp only [execute, conditional] at h
    all_goals
      repeat' first
        | (cases h; done)
        | (cases h; rfl)
        | split at h
  · rw [execute_only special (fun yes => (signing yes).elim) h]
    exact .same rfl

/-- A successful step does not raise the budget and keeps it from getting
negative. -/
theorem step_weight (counted : s.opCount ≤ 201) (done : step c t n s = .ok s') :
    s'.validationWeight ≤ s.validationWeight ∧
      (0 ≤ s.validationWeight → 0 ≤ s'.validationWeight) := by
  obtain ⟨m, s1, small, first | rfl, rfl⟩ := step_inv counted done
  · unfold handle at first
    split at first
    · exact (execute_weight first :)
    · refine Lighter.same ?_
      unfold conditional at first
      repeat' first
        | (cases first; done)
        | (cases first; rfl)
        | split at first
  · exact Lighter.same rfl

end BtcLean.Impl.ISA.Spend
