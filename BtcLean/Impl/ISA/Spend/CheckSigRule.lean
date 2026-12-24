import BtcLean.Impl.ISA.Spend.KeyHashFailedParse

/-!
  # The CHECKSIG answer for an arbitrary script code

  Every legacy and witness v0 spend with one signature asks the same
  question. The locking template only chooses the script code. This module
  states the question once, so that a binary proof about the signature
  helper can serve P2PK, P2PKH, P2SH and the witness programs.

  Checked claims:
  * `checkSignature` returns this answer under both ECDSA script versions.
  * `OP_CHECKSIG` replaces its two operands with the answer or stops with
    SIG_DER, for any other items below them.
  * An empty signature is false without an error. An empty key is never true.
  * A caller that observes the answer's return, result byte and status word
    can tell the three outcomes apart.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {flags : Flags} {ctx : SpendContext} {version : SigVersion}
  {code signature key : List UInt8}

/-- One ECDSA signature check in a script whose bytes after the last executed
OP_CODESEPARATOR are `code`. DERSIG stops a nonempty signature that is not
strict DER. Otherwise the check is true or false. -/
def checkSigAnswer (flags : Flags) (ctx : SpendContext) (version : SigVersion)
    (code signature key : List UInt8) : Except ScriptError Bool :=
  (checkSignatureEncoding flags signature).map fun _ =>
    ctx.checkEcdsa signature key (ecdsaScriptCode version code signature) version

/-- The interpreter's signature check is this answer on its current script
code. It leaves the execution state unchanged. -/
theorem checkSignature_answer (c : Context) (s : ExecState)
    (checker : c.checker = ctx.signatureChecker none none)
    (ecdsa : c.sigVersion ≠ .tapscript) :
    checkSignature c s signature key =
      (checkSigAnswer c.flags ctx c.sigVersion (scriptCode c s) signature key).map (·, s) := by
  unfold checkSignature checkSigAnswer
  rw [checker]
  cases version : c.sigVersion with
  | tapscript => exact absurd version ecdsa
  | base | witnessV0 =>
    cases checkSignatureEncoding c.flags signature <;> rfl

/-- OP_CHECKSIG pops the key and the signature and pushes the answer. -/
theorem checkSig_answer (c : Context) (s : ExecState) {rest : List (List UInt8)}
    (checker : c.checker = ctx.signatureChecker none none)
    (ecdsa : c.sigVersion ≠ .tapscript) (stack : s.stack = key :: signature :: rest) :
    checkSig c false s =
      (checkSigAnswer c.flags ctx c.sigVersion (scriptCode c s) signature key).map
        fun ok => { s with stack := encodeBool ok :: rest } := by
  unfold checkSig
  rw [stack]
  dsimp only
  rw [checkSignature_answer c s checker ecdsa]
  cases checkSigAnswer c.flags ctx c.sigVersion (scriptCode c s) signature key <;> rfl

/-- The encoding rule admits an empty signature, which never verifies. -/
theorem checkSigAnswer_emptySignature :
    checkSigAnswer flags ctx version code [] key = .ok false := by
  simp [checkSigAnswer, checkSignatureEncoding, Except.map, SpendContext.checkEcdsa_nil]

/-- No signature verifies under an empty key. The DER rule still applies first. -/
theorem checkSigAnswer_emptyKey :
    checkSigAnswer flags ctx version code signature [] =
      (checkSignatureEncoding flags signature).map fun _ => false := by
  unfold checkSigAnswer
  congr 1
  funext _
  unfold SpendContext.checkEcdsa
  cases signature.getLast? with
  | none => rfl
  | some method =>
    dsimp only
    split
    · rfl
    exact verifyEncoded_of_failed_parse (.inl rfl)

/-- The three values a caller of the signature helper reads back. `returned`
is the helper's own Boolean, `result` the byte it stores for the script and
`status` the error word. A true return leaves the previous status in place. -/
structure CheckSigReturned (answer : Except ScriptError Bool) (returned result : Bool)
    (before status : BitVec 32) : Prop where
  /-- The helper fails exactly if the encoding rule does. -/
  returns : returned = answer.isOk
  /-- On success the stored byte is the signature decision. -/
  decision : ∀ ok, answer = .ok ok → result = ok ∧ status = before
  /-- On failure the caller finds SIG_DER. -/
  failure : ∀ error, answer = .error error → status = 23

/-- The observed values determine the answer up to the name of the only
error, provided the caller cleared the status word first. -/
theorem CheckSigReturned.answer {answer : Except ScriptError Bool} {returned result : Bool}
    {status : BitVec 32} (h : CheckSigReturned answer returned result 0 status) :
    (answer = .ok true ↔ returned = true ∧ result = true ∧ status = 0) ∧
    (answer = .ok false ↔ returned = true ∧ result = false ∧ status = 0) ∧
    ((∃ error, answer = .error error) ↔ returned = false ∧ status = 23) := by
  obtain ⟨one, two, three⟩ := h
  cases answer with
  | error error =>
    have code := three error rfl
    have no : returned = false := one
    subst no code
    simp
  | ok bit =>
    obtain ⟨same, code⟩ := two bit rfl
    have yes : returned = true := one
    subst yes same code
    cases result <;> simp

end BtcLean.Impl.ISA.Spend
