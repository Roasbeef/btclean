import BtcLean.Impl.ISA.Spend.KeyHashParses
import BtcLean.Impl.ISA.Spend.MultisigStep
import BtcLean.Impl.ISA.Spend.SignatureParse

/-!
  # The outcomes of one pass of the btcd CHECKMULTISIG walk

  btcd checks the encoding of a signature, parses the signature and the key and
  then verifies the signature. This module states what each outcome means for
  the walk of the Script rule. The signature hash is the legacy one or the one
  of BIP143.

  Checked claims:
  * If the key or the signature does not parse, the pass uses only the key.
  * If both parse, the ECDSA verdict over the signature hash decides.
  * A signature that breaks a DER rule stops the walk.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter
open BtcLean.Script.Sighash (legacyBody witnessV0Body)

variable {flags : Flags} {ctx : SpendContext} {script code sig key : List UInt8}
  {sigs keys : List (List UInt8)} {method : UInt8}
  {version : SigVersion}

/-- The context of the walk. -/
def walkContext (flags : Flags) (ctx : SpendContext) (version : SigVersion)
    (script : List UInt8) : Context :=
  ⟨flags, version, ctx.signatureChecker none none, script⟩

/-- The signature hash of an ECDSA signature, over BIP143 for a witness program
and over the legacy message otherwise. -/
def ecdsaMessage (ctx : SpendContext) (version : SigVersion) (code : List UInt8)
    (method : UInt8) : Hash256 :=
  match version with
  | .witnessV0 => witnessV0Body code ctx.amount ctx.tx.body ctx.index method.toUInt32
  | _ => legacyBody code ctx.tx.body ctx.index method.toUInt32

/-- The signature check with the hash type split off. -/
theorem checkEcdsa_message (ecdsa : version ≠ .tapscript) (last : sig.getLast? = some method) :
    ctx.checkEcdsa sig key code version = Secp256k1.Ecdsa.verifyEncoded false key sig.dropLast
      (ecdsaMessage ctx version code method).val := by
  unfold SpendContext.checkEcdsa
  rw [last]
  cases version with
  | tapscript => exact absurd rfl ecdsa
  | _ => rfl

/-- The check fails if the key or the signature does not parse. -/
theorem checkEcdsa_unparsed
    (failed : keyParses key = false ∨ signatureParses sig.dropLast = false) :
    ctx.checkEcdsa sig key code version = false := by
  cases last : sig.getLast? with
  | none =>
    unfold SpendContext.checkEcdsa
    rw [last]
  | some method =>
    by_cases tap : version = .tapscript
    · rw [tap]
      exact ctx.checkEcdsa_tapscript sig key code
    rw [checkEcdsa_message tap last]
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
    (failed : ctx.checkEcdsa sig key code version = false) :
    resume (walkContext flags ctx version script) code (sig :: sigs) (key :: keys) =
      resume (walkContext flags ctx version script) code (sig :: sigs) keys := by
  rw [resume_cons enough]
  change (checkSignatureEncoding flags sig).bind (fun _ => if ctx.checkEcdsa sig key code version
    then _ else _) = _
  rw [encoding_fine fine, failed]
  rfl

/-- The key signed. The pass uses the key and the signature. -/
theorem resume_matched (enough : sigs.length ≤ keys.length)
    (fine : sig = [] ∨ derFault flags sig = none)
    (signed : ctx.checkEcdsa sig key code version = true) :
    resume (walkContext flags ctx version script) code (sig :: sigs) (key :: keys) =
      resume (walkContext flags ctx version script) code sigs keys := by
  rw [resume_cons enough]
  change (checkSignatureEncoding flags sig).bind (fun _ => if ctx.checkEcdsa sig key code version
    then _ else _) = _
  rw [encoding_fine fine, signed]
  rfl

/-- The signature breaks a DER rule. The walk stops. -/
theorem resume_refused {fault : DerFailure} (enough : sigs.length ≤ keys.length)
    (ne : sig ≠ []) (bad : derFault flags sig = some fault) :
    resume (walkContext flags ctx version script) code (sig :: sigs) (key :: keys) =
      .error .sigDer := by
  rw [resume_cons enough]
  change (checkSignatureEncoding flags sig).bind _ = _
  rw [derFault_answer ne, bad]
  rfl

end BtcLean.Impl.ISA.Spend
