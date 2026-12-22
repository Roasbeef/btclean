import BtcLean.Impl.ISA.RV64.EngineWitnessParseData
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierParsed
import BtcLean.Impl.ISA.RV64.ExecuteParseResult

/-!
  # The measured RV64 value parser return

  Checked claims:
  * The linked parser returns regardless of the retained consensus word.
  * Both error blocks return the linked error to the same caller.
  * Key and signature success restore the original hash type.
  * A non-nil error rules out verification for every digest.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

/-- The final caller state, including the actual interface and the
linked error text, is attached to the same parse exit. -/
structure ParseReturned (t u w : State) (method : UInt8) (signature key : Script.Token)
    (bits : Word := 0) : Prop where
  /-- The key branch or signature reply selects this return path. -/
  start : ParseExitWith bits t method signature key u
  /-- The linked interface and message are still present on return. -/
  issue : ParseIssue w.mem
  /-- The checked caller executes its terminal return. -/
  ret : Returns permissions u (· = w)
  /-- The method and interface words reflect the two parse results. -/
  regs : ParseRegisters u.mem encodingSP (u.regs 27)
    (keyParses key.data && signatureParses signature.data.dropLast) method w

/-- Key failure, signature failure and success all use the saved
link to return to the enclosing parser at the call's continuation. -/
theorem ParseExitWith.returns {bits : Word}
    (start : ParseExitWith bits t method signature key u)
    (kept : Core.Heap.Preserved live old 296 m t.mem)
    (base : Loaded live old t.mem btcdRV64ParseBaseSigAndPubkeyBase
      btcdRV64ParseBaseSigAndPubkey
      (TextAccess permissions btcdRV64ParseBaseSigAndPubkeyBase
        btcdRV64ParseBaseSigAndPubkey.size))
    (outer : t.regs 1 = btcdRV64ParseBaseSigVerifierBase + 134)
    (loaded : Segment.Installed m verifierData) :
    ∃ w, ParseReturned t u w method signature key bits := by
  have held := start.1
  have issue := parseIssue loaded (kept.trans held.kept)
  have code := base.after held.kept
  obtain ⟨saved, _, _, _, _, _, _, _, _, value⟩ := held.saved
  have link : readLE u.mem encodingSP 8 = btcdRV64ParseBaseSigVerifierBase + 134 :=
    saved.trans outer
  have run : RunToRet (some permissions) u
      (ParseRegisters u.mem encodingSP (u.regs 27)
        (keyParses key.data && signatureParses signature.data.dropLast) method) := by
    have branch := start.2.2
    cases ok : keyParses key.data <;> simp only [ok, ↓reduceIte,
      Bool.false_and, Bool.true_and] at branch ⊢
    · have err := parseError (.inr rfl) code.1 code.2.1 held.stack
        (readable (by decide)) (by decide) link ⟨by decide, readable (by decide)⟩
        ⟨by decide, readable (by decide)⟩ issue.1 issue.2.1 method
      rw [← branch] at err
      exact err
    have ans := parseResult code.1 code.2.1 held.stack (readable (by decide))
      (by decide) link ⟨by decide, readable (by decide)⟩ ⟨by decide, readable (by decide)⟩
      issue.1 issue.2.1 method value _ branch.2
    rw [← branch.1] at ans
    exact ans
  obtain ⟨before, w, path, op, step, regs⟩ := run
  have mem : w.mem = u.mem := regs.2.2.2.1
  exact ⟨w, start, mem.symm ▸ issue, ⟨before, w, path, op, step, rfl⟩, regs⟩

/-- The original zero-word parser also returns at the enclosing continuation. -/
theorem ParseExit.returns (start : ParseExit t method signature key u)
    (entry : ParserEntry m body i sig h signature key a s t)
    (loaded : Segment.Installed m verifierData) :
    ∃ w, ParseReturned t u w method signature key :=
  ParseExitWith.returns start entry.kept (entry.code 5 rfl) entry.path.links.1 loaded

/-- The interface word distinguishes joint success from either failure,
even when the signature's original hash-type byte was zero. -/
theorem ParseReturned.acceptedWith {bits : Word}
    (run : ParseReturned t u w method signature key bits) :
    w.regs 11 = 0 ↔ keyParses key.data = true ∧ signatureParses signature.data.dropLast = true := by
  obtain ⟨_, _, _, _, _, tag, _⟩ := run.regs
  rw [tag, ← Bool.and_eq_true]
  split
  · exact iff_of_true rfl (by assumption)
  exact iff_of_false (by decide) (by assumption)

/-- The zero-word caller sees the same nil interface on joint success. -/
theorem ParseReturned.accepted (run : ParseReturned t u w method signature key) :
    w.regs 11 = 0 ↔ keyParses key.data = true ∧ signatureParses signature.data.dropLast = true :=
  run.acceptedWith

/-- A non-nil interface excludes independent ECDSA verification for
any digest, without selecting a transaction digest. -/
theorem ParseReturned.rejectedWith {bits : Word}
    (run : ParseReturned t u w method signature key bits)
    (err : w.regs 11 ≠ 0) (digest : List UInt8) :
    Secp256k1.Ecdsa.verifyEncoded false key.data signature.data.dropLast digest = false := by
  apply verifyEncoded_of_failed_parse
  by_cases ok : keyParses key.data = true
  · right
    exact Bool.eq_false_iff.mpr (fun good => err (run.acceptedWith.mpr ⟨ok, good⟩))
  exact Or.inl (Bool.eq_false_iff.mpr ok)

/-- The zero-word caller also excludes verification on either parse error. -/
theorem ParseReturned.rejected (run : ParseReturned t u w method signature key)
    (err : w.regs 11 ≠ 0) (digest : List UInt8) :
    Secp256k1.Ecdsa.verifyEncoded false key.data signature.data.dropLast digest = false :=
  run.rejectedWith err digest

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
