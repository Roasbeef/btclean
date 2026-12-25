import BtcLean.Impl.ISA.Spend.WitnessVersions
import BtcLean.Impl.ISA.X86.ScriptHashRules
import BtcLean.Impl.ISA.X86.WitnessNativeRules

/-!
  # The reference rule for a nested witness program

  The redeem script of a script hash can be a witness program. Then the
  unlocking script must be exactly the push of the redeem script, and the
  witness satisfies the program.

  Checked claims:
  * If the redeem script leaves a true top, the reference verdict is the one of
    the program, or an error if the unlocking script is not that push.
  * After such a push the redeem script leaves two elements.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.ISA.Spend (eval_witnessProgram witnessProgram_short versionZeroScript)
open BtcLean.Script (SpendContext SpendError eval verifyScript verifyWitnessProgram pushEncoding
  castToBool)

variable {flags : Script.Flags} {ctx : SpendContext} {sig lock code program : List UInt8}
  {witness rest rows : List (List UInt8)} {version : Nat}

/-- The verdict once the redeem script is known, if the call ends with `last`
after a true top. The rest of the stack is `rest`. -/
def redeemWith (last : Except SpendError Unit) (flags : Script.Flags) (ctx : SpendContext)
    (code : List UInt8) (rest : List (List UInt8)) : Except SpendError Unit :=
  match Script.eval flags .base (ctx.signatureChecker none none) 0 code rest with
  | .error e => .error (.script e)
  | .ok stack => if topTrue stack then last else .error .evalFalse

/-- The rule for a script hash, if the call ends with `last` after a true top
of the redeem script. -/
def hashWith (last : Except SpendError Unit) (flags : Script.Flags) (ctx : SpendContext)
    (sig code : List UInt8) (rest : List (List UInt8)) : Except SpendError Unit :=
  if Script.isPushOnly sig then redeemWith last flags ctx code rest else .error .sigPushOnly

/-- The rule after a true top, for a redeem script `code` that is a witness
program. -/
def nestedRule (flags : Script.Flags) (ctx : SpendContext) (witness : List (List UInt8))
    (version : Nat) (sig code program : List UInt8) : Except SpendError Unit :=
  if sig = pushEncoding code then verifyWitnessProgram flags ctx witness version program true
  else .error .witnessMalleatedP2sh

/-- The locking script accepts, and the redeem script is a witness program. -/
theorem verify_nested (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (bare : Script.witnessProgram? lock = none) (yes : Script.isPayToScriptHash lock = true)
    (first : eval flags .base (ctx.signatureChecker none none) 0 sig [] = .ok (code :: rest))
    (second : eval flags .base (ctx.signatureChecker none none) 0 lock (code :: rest) = .ok rows)
    (top : topTrue rows = true) (some : Script.witnessProgram? code = some (version, program)) :
    verifyScript flags ctx sig lock witness =
      hashWith (nestedRule flags ctx witness version sig code program) flags ctx sig code rest := by
  unfold verifyScript hashWith redeemWith nestedRule
  rw [legacyStacks_top first second, top, bare, p2sh, yes, on]
  unfold Script.verifyPayToScriptHash
  cases push : Script.isPushOnly sig
  · simp [bind, Except.bind]
  cases third : eval flags .base (ctx.signatureChecker none none) 0 code rest with
  | error e => simp [bind, Except.bind, third]
  | ok stack =>
    cases stack with
    | nil => simp [bind, Except.bind, topTrue, third]
    | cons a stack =>
      cases truth : castToBool a
      · simp [bind, Except.bind, topTrue, third, truth]
      by_cases canonical : sig = pushEncoding code
      · cases result : verifyWitnessProgram flags ctx witness version program true <;>
          simp [bind, Except.bind, Except.map, topTrue, third, truth, on, some, canonical, result]
      · simp [bind, Except.bind, topTrue, third, truth, on, some, canonical]

/-- The script with a version 0 program can be pushed. -/
theorem versionZero_short (short : program.length ≤ 40) :
    (versionZeroScript program).length ≤ 520 := by
  simp [versionZeroScript, pushEncoding, show program.length < 76 by omega]
  omega

/-- After the canonical push of a redeem script that leaves a true top, the
verdict is the one for the program. -/
theorem nested_canonical (small : code.length ≤ 520) (canonical : sig = pushEncoding code)
    {stack : List (List UInt8)}
    (third : eval flags .base (ctx.signatureChecker none none) 0 code rest = .ok stack)
    (top : topTrue stack = true) :
    hashWith (nestedRule flags ctx witness version sig code program) flags ctx sig code rest =
      verifyWitnessProgram flags ctx witness version program true := by
  have push : Script.isPushOnly sig = true := by
    simpa [canonical] using Script.isPushOnly_pushes [code] (by simpa using small)
  rw [hashWith, push, ite_eq_left rfl, redeemWith, third]
  simp only [top, ↓reduceIte, nestedRule, canonical]

/-- After a canonical push of the redeem script two elements are left: the
version and the program. -/
theorem nested_two (shape : Script.witnessProgram? code = some (version, program))
    {stack : List (List UInt8)}
    (first : eval flags .base (ctx.signatureChecker none none) 0 (pushEncoding code) [] =
      .ok (code :: rest))
    (third : eval flags .base (ctx.signatureChecker none none) 0 code rest = .ok stack) :
    stack.length = 2 := by
  have one := Script.eval_pushes (flags := flags) (sigVersion := .base) (validationWeight := 0)
    (checker := ctx.signatureChecker none none) [code] [] (by
      simpa using witnessProgram_short shape) (by simp) (by simp)
  rw [List.flatMap_singleton, first] at one
  obtain rfl : rest = [] := by simpa using one
  obtain ⟨item, two⟩ := eval_witnessProgram (flags := flags) shape
    (ctx.signatureChecker none none)
  rw [two] at third
  rw [← Except.ok.inj third]
  rfl

/-- The push has at most five bytes before the data. -/
theorem push_short (bytes : List UInt8) :
    (Script.pushEncoding bytes).length ≤ bytes.length + 5 := by
  unfold Script.pushEncoding
  dsimp only
  split
  · simp
  split
  · simp
  split <;> simp

end BtcLean.Impl.ISA.X86.ScriptHash
