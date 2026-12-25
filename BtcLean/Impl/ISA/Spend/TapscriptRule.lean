import BtcLean.Impl.ISA.TaprootParsed
import BtcLean.Script.Interpreter.PolicySignature
import BtcLean.Script.Spend.SpendChecker

/-!
  # The rule for one signature check in tapscript

  A tapscript signature check depends on the budget of the input, on the length
  of the key and on one Schnorr check. The answer here has the same order of
  tests as btcd. It does not tell the errors apart, since btcd and Bitcoin Core
  use different error values.

  Checked claims:
  * The answer is the one of the Script interpreter under any policy flags. An
    error of the interpreter is no answer here.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.ISA.Taproot (accepts accepts_iff)
open BtcLean.Script BtcLean.Script.Interpreter

/-- The answer of one tapscript signature check with the budget `weight`. The
flag `discourage` forbids keys of an unknown length, and `accepted` is the
answer of the Schnorr check. There is no answer if the script fails. -/
def tapscriptCheck (weight : Int) (discourage accepted : Bool) (sig key : List UInt8) :
    Option Bool :=
  if sig ≠ [] ∧ weight < 50 then none
  else if key = [] then none
  else if key.length ≠ 32 ∧ discourage then none
  else if sig = [] then some false
  else if key.length = 32 ∧ ¬accepted then none
  else some true

variable {p : PolicyFlags} {c : Context} {s : ExecState} {ctx : SpendContext}
  {annex : Option (List UInt8)} {leaf : Hash256} {sig key : List UInt8}

/-- The interpreter gives the same answer, and it lowers the budget of a
signature that is not empty by 50. -/
theorem tapscriptCheck_checkSignature (version : c.sigVersion = .tapscript)
    (checker : c.checker = ctx.signatureChecker annex (some leaf)) :
    (checkSignatureWith p c s sig key).toOption =
      (tapscriptCheck s.validationWeight p.discourageUpgradablePubkeyType
        (accepts ctx annex key sig (some { tapleafHash := leaf
                                           codeSeparatorPosition := codeSeparatorPosition s }))
        sig key).map fun ok =>
          (ok, { s with
            validationWeight := if sig = [] then s.validationWeight
              else s.validationWeight - 50 }) := by
  have schnorr := accepts_iff (ctx := ctx) (annex := annex) (key := key) (sig := sig)
    (ext := some { tapleafHash := leaf, codeSeparatorPosition := codeSeparatorPosition s })
  have low : (s.validationWeight - 50 < 0) = (s.validationWeight < 50) := by
    rw [eq_iff_iff]
    omega
  generalize accepts ctx annex key sig _ = accepted at schnorr ⊢
  unfold checkSignatureWith tapscriptCheck
  rw [version, checker]
  by_cases unsigned : sig = []
  · subst unsigned
    by_cases keyless : key = []
    · simp [keyless, Except.toOption]
    by_cases size : key.length = 32
    · simp [keyless, size, Except.toOption]
    cases policy : p.discourageUpgradablePubkeyType <;>
      simp [keyless, size, Except.toOption]
  have signed : sig.isEmpty = false := by simpa using unsigned
  by_cases small : s.validationWeight < 50
  · simp [unsigned, signed, small, low, Except.toOption]
  by_cases keyless : key = []
  · simp [unsigned, signed, small, low, keyless, Except.toOption]
  by_cases size : key.length = 32
  · cases accepted <;>
    cases check : ctx.checkSchnorrSignature annex (some { tapleafHash := leaf
                                                          codeSeparatorPosition :=
                                                            codeSeparatorPosition s }) sig key <;>
      simp_all [codeSeparatorPosition, SpendContext.signatureChecker, bind, Except.bind,
        Except.toOption, Except.mapError] <;>
      simp [show ¬s.validationWeight < 50 by omega, unsigned]
  cases policy : p.discourageUpgradablePubkeyType <;>
    simp [unsigned, signed, small, low, keyless, size, Except.toOption]

end BtcLean.Impl.ISA.Spend
