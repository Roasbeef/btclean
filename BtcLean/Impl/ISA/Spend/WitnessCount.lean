import BtcLean.Impl.ISA.Spend.StepBounds
import BtcLean.Script.Spend.WitnessProgram

/-!
  # The number of items of a valid P2WSH witness

  EvalScript compares the size of the stack with 1000 only after each
  opcode. The first stack may be larger. An opcode removes at most 43
  elements: a multisig with 20 keys and 20 signatures. A larger first stack
  thus fails at the first opcode, and a script without an opcode leaves the
  stack as it was.

  Checked claims:
  * `eval_start`: a script that ends well started with at most 1043 elements,
    or it has no opcode.
  * `witness_count`: the witness of a valid P2WSH spend has at most 1044
    items.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {c : Context} {t : Token} {n : Nat} {s s' : ExecState} {data : List UInt8}

/-- The step removes at most 43 elements. -/
private def Close (s s' : ExecState) : Prop := s.stack.length ≤ s'.stack.length + 43

private theorem unary_close {f : Int → Int} (h : unary f s = .ok s') : Close s s' := by
  unfold unary at h
  unfold Close
  aesop (add norm simp [bind, Except.bind]) (add safe (by omega))

private theorem binary_close {f : Int → Int → Int} (h : binary f s = .ok s') :
    s.stack.length ≤ s'.stack.length + 1 := by
  unfold binary at h
  aesop (add norm simp [bind, Except.bind]) (add safe (by omega))

private theorem within_close (h : within s = .ok s') : Close s s' := by
  unfold within at h
  unfold Close
  aesop (add norm simp [bind, Except.bind]) (add safe (by omega))

private theorem pick_close {roll : Bool} (h : pickOrRoll roll s = .ok s') : Close s s' := by
  unfold pickOrRoll at h
  unfold Close
  split at h
  · rename_i eq
    rw [eq]
    obtain ⟨v, -, h⟩ := bind_eq_ok.mp h
    have := List.length_eraseIdx_le (‹List UInt8› :: ‹List (List UInt8)›) v.toNat
    dsimp only at h
    split at h
    · cases h
    cases roll <;> split at h <;> cases h <;>
      simp only [List.length_cons] at * <;> grind
  · cases h

private theorem verify_close {e : ScriptError} (h : verifyTop e s = .ok s') :
    s.stack.length ≤ s'.stack.length + 1 := by
  unfold verifyTop at h
  aesop

private theorem multisig_close {verify : Bool} (h : checkMultiSig c verify s = .ok s') :
    Close s s' := by
  unfold checkMultiSig at h
  unfold Close
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨keys, -, h⟩ := bind_eq_ok.mp h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨sigs, -, h⟩ := bind_eq_ok.mp h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨success, -, h⟩ := bind_eq_ok.mp h
  split at h
  · cases h
  split at h
  · split at h <;> cases h
    simp only [List.length_drop]
    omega
  · cases h
    simp only [List.length_cons, List.length_drop]
    omega

private theorem signature_stack {sig key : List UInt8} {r : Bool × ExecState}
    (h : checkSignature c s sig key = .ok r) : r.2.stack = s.stack := by
  unfold checkSignature at h
  aesop (add norm simp [bind, Except.bind, checkSignatureEncoding])

private theorem checkSig_close {verify : Bool} (h : checkSig c verify s = .ok s') :
    Close s s' := by
  unfold checkSig at h
  unfold Close
  split at h
  · rename_i eq
    obtain ⟨⟨bit, s1⟩, answer, done⟩ := bind_eq_ok.mp h
    rw [eq]
    clear h
    aesop (add safe (by omega))
  · cases h

private theorem checkSigAdd_close (h : checkSigAdd c s = .ok s') : Close s s' := by
  unfold checkSigAdd at h
  unfold Close
  split at h
  · cases h
  split at h
  · rename_i eq
    obtain ⟨v, -, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨bit, s1⟩, answer, done⟩ := bind_eq_ok.mp h
    rw [eq]
    cases done
    simp only [List.length_cons]
    omega
  · cases h

private theorem conditional_close {o : Opcode} {live : Bool}
    (h : conditional c o live s = .ok s') : Close s s' := by
  unfold conditional at h
  unfold Close
  aesop (add safe (by omega))

private theorem shuffle_close {o : Opcode} (h : applyShuffle o s = .ok s') : Close s s' := by
  unfold applyShuffle at h
  unfold Close
  split at h
  · rename_i eq
    cases h
    unfold shuffle at eq
    split at eq <;> cases eq <;> rename_i same <;> rw [same] <;> (try split) <;>
      simp only [List.length_cons] <;> omega
  · cases h

private theorem execute_close {o : Opcode} (h : execute c data n o s = .ok s') :
    Close s s' := by
  cases o
  case checkMultiSig verify => exact multisig_close (by simpa only [execute] using h)
  case checkSigAdd => exact checkSigAdd_close (by simpa only [execute] using h)
  case numEqual verify =>
    simp only [execute] at h
    obtain ⟨s1, first, h⟩ := bind_eq_ok.mp h
    have one := binary_close first
    unfold Close
    split at h
    · have two := verify_close h
      omega
    · cases h
      omega
  all_goals
    simp only [execute, checkLockTimeVerify, checkSequenceVerify, equal, hashTop, push] at h
    first
    | exact unary_close h
    | exact (binary_close h).trans (by omega)
    | exact within_close h
    | exact pick_close h
    | exact (verify_close h).trans (by omega)
    | exact checkSig_close h
    | exact conditional_close h
    | exact shuffle_close h
    | (unfold Close
       repeat' first
        | (cases h; done)
        | (cases h; simp_all; done)
        | (cases h; simp_all; omega)
        | split at h)

/-- A successful step removes at most 43 elements. -/
theorem step_close (counted : s.opCount ≤ 201) (done : step c t n s = .ok s') :
    s.stack.length ≤ s'.stack.length + 43 := by
  obtain ⟨m, s1, small, first | rfl, rfl⟩ := step_inv counted done
  · unfold handle at first
    split at first
    · exact (execute_close first :)
    · exact (conditional_close first :)
  · exact Nat.le_add_right _ _

variable {flags : Script.Flags} {version : SigVersion} {checker : SignatureChecker}
  {weight : Int} {code program : List UInt8} {stack final : List (List UInt8)}

/-- A script that ends well started with at most 1043 elements, unless it has
no opcode. -/
theorem eval_start (ran : Script.eval flags version checker weight code stack = .ok final) :
    stack.length ≤ 1043 ∨ final = stack := by
  unfold Script.eval evalState at ran
  split at ran
  · cases ran
  unfold run at ran
  split at ran
  · split at ran <;> cases ran
    exact .inr rfl
  split at ran
  · cases ran
  split at ran
  · cases ran
  rename_i next done
  have few := step_stackCount_le done
  have close := step_close (by change 0 ≤ 201; omega) done
  change stack.length ≤ _ at close
  exact .inl (by omega)

/-- The witness of a valid P2WSH spend has at most 1044 items. -/
theorem witness_count {ctx : SpendContext} {witness : List (List UInt8)} {wrapped : Bool}
    (size : program.length = 32)
    (fine : verifyWitnessProgram flags ctx witness 0 program wrapped = .ok ()) :
    witness.length ≤ 1044 := by
  rw [verifyWitnessProgram, ite_eq_left rfl, ite_eq_left size] at fine
  split at fine
  · cases fine
  split at fine
  swap
  · cases fine
  unfold executeWitnessScript at fine
  simp only [reduceCtorEq, false_and, ↓reduceIte] at fine
  split at fine
  · cases fine
  split at fine
  · cases fine
  · rename_i ran
    have := eval_start ran
    rw [List.length_reverse, List.length_dropLast] at this
    rcases this with few | same
    · omega
    · have := congrArg List.length same
      rw [List.length_reverse, List.length_dropLast] at this
      simp only [List.length_singleton] at this
      omega
  · cases fine

end BtcLean.Impl.ISA.Spend
