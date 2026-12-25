import BtcLean.Impl.ISA.Spend.MultisigAnswer

/-!
  # One step of the CHECKMULTISIG walk

  btcd tests at the head of its loop whether enough keys are left. The Script
  rule makes the same test after each key. This module states the walk with
  the test at the head, so that one pass of the loop is one equation.

  Checked claims:
  * A walk without signatures is true.
  * A walk with fewer keys than signatures is false.
  * One step uses one key. It also uses a signature if the key signed it.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {c : Context} {code sig key : List UInt8} {sigs keys : List (List UInt8)}

/-- The walk with the test of the number of keys at its head. -/
def resume (c : Context) (code : List UInt8) (sigs keys : List (List UInt8)) :
    Except ScriptError Bool :=
  if keys.length < sigs.length then .ok false else matchSignatures c code sigs keys

/-- No signature is left. -/
theorem resume_nil : resume c code [] keys = .ok true := by
  cases keys <;> simp [resume, matchSignatures]

/-- Fewer keys than signatures are left. -/
theorem resume_short (short : keys.length < sigs.length) : resume c code sigs keys = .ok false :=
  ite_eq_left short

/-- With enough keys the walk is the one of the Script rule. -/
theorem resume_enough (enough : sigs.length ≤ keys.length) :
    resume c code sigs keys = matchSignatures c code sigs keys :=
  ite_eq_right (Nat.not_lt.mpr enough)

/-- One pass of the loop. -/
theorem resume_cons (enough : sigs.length ≤ keys.length) :
    resume c code (sig :: sigs) (key :: keys) =
      (checkSignatureEncoding c.flags sig).bind fun _ =>
        if c.checker.checkEcdsa sig key code c.sigVersion then resume c code sigs keys
        else resume c code (sig :: sigs) keys := by
  rw [resume_enough (by simpa using enough), matchSignatures]
  rfl

end BtcLean.Impl.ISA.Spend
