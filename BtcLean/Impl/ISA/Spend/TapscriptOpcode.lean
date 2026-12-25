import BtcLean.Impl.ISA.Spend.SignatureParse
import BtcLean.Impl.ISA.Spend.TapscriptRule
import BtcLean.Script.Interpreter.PolicyOff

/-!
  # The rule for the signature opcodes in tapscript

  OP_CHECKSIG and OP_CHECKSIGADD take their operands off the stack, run one
  signature check and push its answer or a count. This module writes both rules
  in terms of the answer of the signature check.

  Checked claims:
  * Without an answer the rule fails. With an answer it pushes one item and
    lowers the budget of a signature that is not empty by 50.
  * An answer needs a budget of 50 for a signature that is not empty.
  * The consensus flags do not forbid keys of an unknown length.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.ISA.Taproot (accepts)
open BtcLean.Script BtcLean.Script.Interpreter

variable {c : Context} {s : ExecState} {ctx : SpendContext} {annex : Option (List UInt8)}
  {leaf : Hash256} {sig key num : List UInt8} {rest : List (List UInt8)} {weight : Int}
  {discourage accepted bit : Bool}

/-- The answer of a signature check in the state `s` of the leaf script. -/
def leafAnswer (ctx : SpendContext) (annex : Option (List UInt8)) (leaf : Hash256)
    (s : ExecState) (sig key : List UInt8) : Option Bool :=
  tapscriptCheck s.validationWeight false (accepts ctx annex key sig
    (some { tapleafHash := leaf, codeSeparatorPosition := codeSeparatorPosition s })) sig key

/-- The budget after a signature check. -/
def leafWeight (s : ExecState) (sig : List UInt8) : Int :=
  if sig = [] then s.validationWeight else s.validationWeight - 50

/-- An answer needs a budget of 50 for a signature that is not empty. -/
theorem tapscriptCheck_enough (h : tapscriptCheck weight discourage accepted sig key = some bit) :
    sig = [] ∨ 50 ≤ weight := by
  by_contra! no
  unfold tapscriptCheck at h
  rw [ite_eq_left ⟨no.1, by omega⟩] at h
  cases h

/-- The budget does not become negative. -/
theorem leafWeight_nonneg (h : leafAnswer ctx annex leaf s sig key = some bit)
    (start : 0 ≤ s.validationWeight) : 0 ≤ leafWeight s sig := by
  unfold leafWeight
  split
  · exact start
  have := (tapscriptCheck_enough h).resolve_left ‹_›
  omega

/-- The consensus flags do not forbid keys of an unknown length. -/
theorem flagWord_upgradable (flags : Flags) : (flagWord flags).getLsbD 19 = false := by
  cases flags
  decide +revert +kernel

/-- The signature check of the interpreter in terms of the answer. -/
private theorem check_leaf (version : c.sigVersion = .tapscript)
    (checker : c.checker = ctx.signatureChecker annex (some leaf)) :
    (checkSignature c s sig key).toOption = (leafAnswer ctx annex leaf s sig key).map
      fun ok => (ok, { s with validationWeight := leafWeight s sig }) := by
  rw [← checkSignatureWith_none]
  exact tapscriptCheck_checkSignature (p := .none) version checker

/-- The two cases of a result. -/
private theorem to_cases {α : Type} {e : Except ScriptError α} {o : Option α}
    (h : e.toOption = o) : (∃ err, e = .error err ∧ o = none) ∨ ∃ x, e = .ok x ∧ o = some x := by
  cases e with
  | error err => exact .inl ⟨err, rfl, h.symm⟩
  | ok x => exact .inr ⟨x, rfl, h.symm⟩

/-- OP_CHECKSIG fails without an answer. -/
theorem checkSig_leaf_none (version : c.sigVersion = .tapscript)
    (checker : c.checker = ctx.signatureChecker annex (some leaf))
    (stack : s.stack = key :: sig :: rest) (answer : leafAnswer ctx annex leaf s sig key = none) :
    ∃ err, checkSig c false s = .error err := by
  have h := check_leaf (s := s) (sig := sig) (key := key) version checker
  rw [answer] at h
  obtain ⟨err, eq, -⟩ | ⟨x, -, no⟩ := to_cases h
  · refine ⟨err, ?_⟩
    unfold checkSig
    rw [stack]
    dsimp only
    rw [eq]
    rfl
  cases no

/-- OP_CHECKSIG pushes the answer. -/
theorem checkSig_leaf_some (version : c.sigVersion = .tapscript)
    (checker : c.checker = ctx.signatureChecker annex (some leaf))
    (stack : s.stack = key :: sig :: rest)
    (answer : leafAnswer ctx annex leaf s sig key = some bit) :
    checkSig c false s = .ok { s with
      stack := encodeBool bit :: rest, validationWeight := leafWeight s sig } := by
  have h := check_leaf (s := s) (sig := sig) (key := key) version checker
  rw [answer] at h
  obtain ⟨err, -, no⟩ | ⟨x, eq, same⟩ := to_cases h
  · cases no
  cases same
  unfold checkSig
  rw [stack]
  dsimp only
  rw [eq]
  rfl

/-- OP_CHECKSIGADD fails for a count that is no number. -/
theorem checkSigAdd_leaf_number (stack : s.stack = key :: num :: sig :: rest)
    (bad : ∃ err, readNumber num = .error err) : ∃ err, checkSigAdd c s = .error err := by
  obtain ⟨err, eq⟩ := bad
  unfold checkSigAdd
  split
  · exact ⟨_, rfl⟩
  rw [stack]
  dsimp only
  rw [eq]
  exact ⟨_, rfl⟩

/-- OP_CHECKSIGADD fails without an answer. -/
theorem checkSigAdd_leaf_none {n : Int} (version : c.sigVersion = .tapscript)
    (checker : c.checker = ctx.signatureChecker annex (some leaf))
    (stack : s.stack = key :: num :: sig :: rest) (count : readNumber num = .ok n)
    (answer : leafAnswer ctx annex leaf s sig key = none) :
    ∃ err, checkSigAdd c s = .error err := by
  have h := check_leaf (s := s) (sig := sig) (key := key) version checker
  rw [answer] at h
  obtain ⟨err, eq, -⟩ | ⟨x, -, no⟩ := to_cases h
  · refine ⟨err, ?_⟩
    unfold checkSigAdd
    rw [ite_eq_right (not_not.mpr version), stack]
    dsimp only
    rw [count]
    simp only [bind, Except.bind, eq]
  cases no

/-- OP_CHECKSIGADD pushes the new count. -/
theorem checkSigAdd_leaf_some {n : Int} (version : c.sigVersion = .tapscript)
    (checker : c.checker = ctx.signatureChecker annex (some leaf))
    (stack : s.stack = key :: num :: sig :: rest) (count : readNumber num = .ok n)
    (answer : leafAnswer ctx annex leaf s sig key = some bit) :
    checkSigAdd c s = .ok { s with
      stack := ScriptNum.encode (n + if bit then 1 else 0) :: rest,
      validationWeight := leafWeight s sig } := by
  have h := check_leaf (s := s) (sig := sig) (key := key) version checker
  rw [answer] at h
  obtain ⟨err, -, no⟩ | ⟨x, eq, same⟩ := to_cases h
  · cases no
  cases same
  unfold checkSigAdd
  rw [ite_eq_right (not_not.mpr version), stack]
  dsimp only
  rw [count]
  simp only [bind, Except.bind, eq]

/-- OP_CHECKSIGADD needs three items. -/
theorem checkSigAdd_short (few : s.stack.length < 3) : ∃ err, checkSigAdd c s = .error err := by
  unfold checkSigAdd
  split
  · exact ⟨_, rfl⟩
  match h : s.stack with
  | [] => exact ⟨_, rfl⟩
  | [_] => exact ⟨_, rfl⟩
  | [_, _] => exact ⟨_, rfl⟩
  | _ :: _ :: _ :: _ =>
    rw [h] at few
    simp only [List.length_cons] at few
    omega

end BtcLean.Impl.ISA.Spend
