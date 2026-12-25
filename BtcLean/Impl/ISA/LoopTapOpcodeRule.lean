import BtcLean.Impl.ISA.SigOpsBudget
import BtcLean.Impl.ISA.Spend.SignatureParse
import BtcLean.Impl.ISA.Spend.TapscriptRule
import BtcLean.Script.Interpreter.PolicyOff

/-!
  # The Script rule of the signature opcodes in a tapscript

  The rule for one signature check has an answer or an error. The opcodes add
  the operands and the result on the main stack. This module joins both for the
  state of the script loop.

  Checked claims:
  * OP_CHECKSIG replaces the key and the signature by the answer of the check.
  * OP_CHECKSIGADD replaces the key, the number and the signature by the number,
    or by its successor for the answer true.
  * Both opcodes lower the budget by 50 for a signature that is not empty, and
    they fail exactly if the check has no answer or an operand is wrong.
  * The budget stays in the range of the 32-bit field of btcd.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.ISA.Spend (tapscriptCheck tapscriptCheck_checkSignature)
open BtcLean.Impl.ISA.Taproot (accepts remaining)
open BtcLean.Script BtcLean.Script.Interpreter

variable {c : Context} {s : ExecState} {ctx : SpendContext} {annex : Option (List UInt8)}
  {leaf : Hash256} {sig key number : List UInt8} {rest : List (List UInt8)}

/-- A rule without a result has failed. -/
theorem failed_of {α : Type} {out : Except ScriptError α} (none : out.toOption = none) :
    ∃ err, out = .error err := by
  cases out with
  | error err => exact ⟨err, rfl⟩
  | ok _ => cases none

/-- A rule with a result has succeeded. -/
theorem passed_of {α : Type} {out : Except ScriptError α} {x : α} (some : out.toOption = some x) :
    out = .ok x := by
  cases out with
  | error _ => cases some
  | ok _ => cases some; rfl

/-- The answer of the check of `sig` under `key` in the state `s`. -/
def tapAnswer (ctx : SpendContext) (annex : Option (List UInt8)) (leaf : Hash256) (s : ExecState)
    (sig key : List UInt8) : Option Bool :=
  tapscriptCheck s.validationWeight false
    (accepts ctx annex key sig (some ⟨leaf, 0, codeSeparatorPosition s⟩)) sig key

/-- The budget after a check of the signature `sig`. -/
def tapWeight (s : ExecState) (sig : List UInt8) : Int :=
  if sig = [] then s.validationWeight else s.validationWeight - 50

/-- The word in the memory after the check. -/
theorem remaining_weight : remaining (BitVec.ofInt 32 s.validationWeight) sig =
    BitVec.ofInt 32 (tapWeight s sig) := by
  unfold remaining tapWeight
  split
  · rfl
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.sub_eq_add_neg]
  rfl

/-- The signed value of the budget. -/
theorem weight_int (range : 0 ≤ s.validationWeight ∧ s.validationWeight < 2 ^ 31) :
    (BitVec.ofInt 32 s.validationWeight).toInt = s.validationWeight := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- With an answer the new budget is in the range too. -/
theorem weight_range (range : 0 ≤ s.validationWeight ∧ s.validationWeight < 2 ^ 31) {ok : Bool}
    (answer : tapAnswer ctx annex leaf s sig key = some ok) :
    0 ≤ tapWeight s sig ∧ tapWeight s sig < 2 ^ 31 := by
  unfold tapWeight
  by_cases unsigned : sig = []
  · rwa [ite_eq_left unsigned]
  rw [ite_eq_right unsigned]
  have enough : 50 ≤ s.validationWeight := by
    by_contra! low
    unfold tapAnswer tapscriptCheck at answer
    rw [ite_eq_left ⟨unsigned, low⟩] at answer
    cases answer
  omega

/-- The policy flag for keys of an unknown length is clear. -/
theorem flagWord_known (flags : Script.Flags) : (Spend.flagWord flags).getLsbD 19 = false := by
  cases flags
  decide +revert +kernel

/-- One signature check in a tapscript. -/
theorem checkSignature_tapscript (version : c.sigVersion = .tapscript)
    (checker : c.checker = ctx.signatureChecker annex (some leaf)) :
    (checkSignature c s sig key).toOption = (tapAnswer ctx annex leaf s sig key).map fun ok =>
      (ok, { s with validationWeight := tapWeight s sig }) := by
  rw [← checkSignatureWith_none]
  exact tapscriptCheck_checkSignature (p := .none) version checker

/-- OP_CHECKSIG in a tapscript. -/
theorem checkSig_tapscript (version : c.sigVersion = .tapscript)
    (checker : c.checker = ctx.signatureChecker annex (some leaf))
    (stack : s.stack = key :: sig :: rest) :
    (checkSig c false s).toOption = (tapAnswer ctx annex leaf s sig key).map fun ok =>
      { s with stack := encodeBool ok :: rest, validationWeight := tapWeight s sig } := by
  have rule := checkSignature_tapscript (s := s) (sig := sig) (key := key) version checker
  unfold checkSig
  rw [stack]
  dsimp only
  generalize checkSignature c s sig key = one at rule ⊢
  generalize tapAnswer ctx annex leaf s sig key = answer at rule ⊢
  cases answer with
  | none => cases one with
    | error e => rfl
    | ok r => cases rule
  | some ok => cases one with
    | error e => cases rule
    | ok r => cases rule; rfl

/-- OP_CHECKSIGADD in a tapscript. -/
theorem checkSigAdd_tapscript (version : c.sigVersion = .tapscript)
    (checker : c.checker = ctx.signatureChecker annex (some leaf))
    (stack : s.stack = key :: number :: sig :: rest) :
    (checkSigAdd c s).toOption = (readNumber number).toOption.bind fun n =>
      (tapAnswer ctx annex leaf s sig key).map fun ok =>
        { s with stack := ScriptNum.encode (n + if ok then 1 else 0) :: rest
                 validationWeight := tapWeight s sig } := by
  have rule := checkSignature_tapscript (s := s) (sig := sig) (key := key) version checker
  unfold checkSigAdd
  rw [ite_eq_right (fun no => no version), stack]
  dsimp only
  generalize readNumber number = num
  cases num with
  | error e => rfl
  | ok n =>
    generalize checkSignature c s sig key = one at rule ⊢
    generalize tapAnswer ctx annex leaf s sig key = answer at rule ⊢
    cases answer with
    | none => cases one with
      | error e => rfl
      | ok r => cases rule
    | some ok => cases one with
      | error e => cases rule
      | ok r => cases rule; rfl

end BtcLean.Impl.ISA.Loop
