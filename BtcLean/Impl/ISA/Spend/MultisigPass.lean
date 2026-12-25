import BtcLean.Impl.ISA.Spend.KeyHashParses
import BtcLean.Impl.ISA.Spend.MultisigStep
import BtcLean.Impl.ISA.Spend.SignatureParse

/-!
  # The outcomes of one pass of the btcd CHECKMULTISIG walk

  btcd checks the encoding of a signature, parses the signature and the key and
  then verifies the signature. This module states what each outcome means for
  the walk of the Script rule. The script code is that of a legacy script.

  Checked claims:
  * If the key or the signature does not parse, the pass uses only the key.
  * If both parse, the ECDSA verdict over the legacy signature hash decides.
  * A signature that breaks a DER rule stops the walk.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter
open BtcLean.Script.Sighash (legacyBody)

variable {flags : Flags} {ctx : SpendContext} {script code sig key : List UInt8}
  {sigs keys : List (List UInt8)} {method : UInt8}

/-- The context of the walk in a legacy script. -/
def walkContext (flags : Flags) (ctx : SpendContext) (script : List UInt8) : Context :=
  ⟨flags, .base, ctx.signatureChecker none none, script⟩

/-- The signature check of a legacy script, with the hash type split off. -/
theorem checkEcdsa_legacy (last : sig.getLast? = some method) :
    ctx.checkEcdsa sig key code .base = Secp256k1.Ecdsa.verifyEncoded false key sig.dropLast
      (legacyBody code ctx.tx.body ctx.index method.toUInt32).val := by
  unfold SpendContext.checkEcdsa
  rw [last]
  rfl

/-- The check fails if the key or the signature does not parse. -/
theorem checkEcdsa_unparsed
    (failed : keyParses key = false ∨ signatureParses sig.dropLast = false) :
    ctx.checkEcdsa sig key code .base = false := by
  cases last : sig.getLast? with
  | none =>
    unfold SpendContext.checkEcdsa
    rw [last]
  | some method =>
    rw [checkEcdsa_legacy last]
    exact verifyEncoded_of_failed_parse failed

/-- The encoding check passes. -/
theorem encoding_fine (fine : sig = [] ∨ derFault flags sig = none) :
    checkSignatureEncoding flags sig = .ok () := by
  by_cases none : sig = []
  · subst none
    unfold checkSignatureEncoding
    simp
  rw [derFault_answer none, ite_eq_left (fine.resolve_left none)]

/-- The key did not sign. The pass uses only the key. -/
theorem resume_unmatched (enough : sigs.length ≤ keys.length)
    (fine : sig = [] ∨ derFault flags sig = none)
    (failed : ctx.checkEcdsa sig key code .base = false) :
    resume (walkContext flags ctx script) code (sig :: sigs) (key :: keys) =
      resume (walkContext flags ctx script) code (sig :: sigs) keys := by
  rw [resume_cons enough]
  change (checkSignatureEncoding flags sig).bind (fun _ => if ctx.checkEcdsa sig key code .base
    then _ else _) = _
  rw [encoding_fine fine, failed]
  rfl

/-- The key signed. The pass uses the key and the signature. -/
theorem resume_matched (enough : sigs.length ≤ keys.length)
    (fine : sig = [] ∨ derFault flags sig = none)
    (signed : ctx.checkEcdsa sig key code .base = true) :
    resume (walkContext flags ctx script) code (sig :: sigs) (key :: keys) =
      resume (walkContext flags ctx script) code sigs keys := by
  rw [resume_cons enough]
  change (checkSignatureEncoding flags sig).bind (fun _ => if ctx.checkEcdsa sig key code .base
    then _ else _) = _
  rw [encoding_fine fine, signed]
  rfl

/-- The signature breaks a DER rule. The walk stops. -/
theorem resume_refused {fault : DerFailure} (enough : sigs.length ≤ keys.length)
    (ne : sig ≠ []) (bad : derFault flags sig = some fault) :
    resume (walkContext flags ctx script) code (sig :: sigs) (key :: keys) = .error .sigDer := by
  rw [resume_cons enough]
  change (checkSignatureEncoding flags sig).bind _ = _
  rw [derFault_answer ne, bad]
  rfl

end BtcLean.Impl.ISA.Spend
