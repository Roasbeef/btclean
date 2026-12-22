import BtcLean.Impl.ISA.X86.EngineWitnessParseData
import BtcLean.Impl.ISA.X86.EngineWitnessVerifierParsed
import BtcLean.Impl.ISA.X86.ExecuteParseResult

/-!
  # The x86-64 value parser returns to the base verifier

  Checked claims:
  * The linked parser returns regardless of the retained consensus word.
  * Each signature branch and the key-failure branch reach a checked
    RET, consuming the original link with the measured hash method
    or the two words of the pinned error.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}


variable {method : UInt8}

/-- The parser returns to +118 with a nil interface exactly when
both operands parse. It restores the original hash method on success. -/
structure ParseReturned (out u w : State) (method : UInt8) (signature key : Script.Token) :
    Prop where
  /-- The key failure or signature response determines the return block. -/
  start : ParseExit out method signature key u
  /-- At return, the original linked interface and message are still present. -/
  issue : ParseIssue w.mem
  /-- The linked parser executed its RET. -/
  ret : Returns permissions u (· = w)
  /-- The hash method and error pair reflect both checks on the actual slices. -/
  regs : ParseRegisters u.mem valueFrame u.fsBase u.regs
    (keyParses key.data && signatureParses signature.data.dropLast) method w

/-- The linked branches expose the parser result for the two measured
argument slices. The signature branch is unreachable for a failed key. -/
theorem ParseExit.returnsWith (start : ParseExit out method signature key u)
    (kept : Core.Heap.Preserved live old 296 m out.mem)
    (base : Loaded live old out.mem btcdAMD64ParseBaseSigAndPubkeyBase
      btcdAMD64ParseBaseSigAndPubkey
      (UserSpan permissions.executable btcdAMD64ParseBaseSigAndPubkeyBase
        btcdAMD64ParseBaseSigAndPubkey.size))
    (loaded : Segment.Installed m verifierData) :
    ∃ w, ParseReturned out u w method signature key := by
  have held := start.1
  have issue := parseIssue loaded (kept.trans held.kept)
  have code := base.after held.kept
  obtain ⟨saved, _, _, link, _⟩ := held.saved
  have run : RunToRet (some permissions) u
      (ParseRegisters u.mem valueFrame u.fsBase u.regs
        (keyParses key.data && signatureParses signature.data.dropLast) method) := by
    have branch := start.2.2
    cases ok : keyParses key.data <;> simp only [ok, ↓reduceIte,
      Bool.false_and, Bool.true_and] at branch ⊢
    · have err := parseError (f := u.flags) (fs := u.fsBase) (.inr rfl) code.1 code.2.1
        (readable (by decide)) start.2.1 link (readable (by decide)) (readable (by decide))
        issue.1 issue.2.1 method
      rw [← branch] at err
      exact err
    have ans := parseResult (f := u.flags) (fs := u.fsBase) code.1 code.2.1 (readable (by decide))
      start.2.1 link (readable (by decide)) (readable (by decide)) issue.1 issue.2.1 method
      saved _ branch.2
    rw [← branch.1] at ans
    exact ans
  obtain ⟨before, w, path, op, step, regs⟩ := run
  have mem : w.mem = u.mem := regs.2.2.2.2.2.2.2.1
  exact ⟨w, start, mem.symm ▸ issue, ⟨before, w, path, op, step, rfl⟩, regs⟩

/-- The original zero-word parser also returns at the enclosing continuation. -/
theorem ParseExit.returns (start : ParseExit out method signature key u)
    (entry : ParserEntry m body i sig h signature key s v out)
    (loaded : Segment.Installed m verifierData) :
    ∃ w, ParseReturned out u w method signature key :=
  start.returnsWith entry.kept (entry.code 3 rfl) loaded

/-- The interface word, including when the original hash method is zero,
distinguishes a successful parse from either parsing failure. -/
theorem ParseReturned.accepted (run : ParseReturned out u w method signature key) :
    w.regs 3 = 0 ↔ keyParses key.data = true ∧ signatureParses signature.data.dropLast = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, tag, _⟩ := run.regs
  rw [tag, ← Bool.and_eq_true]
  split
  · exact iff_of_true rfl (by assumption)
  exact iff_of_false (by decide) (by assumption)

/-- A non-nil interface from the checked caller excludes independent
verification for all digests, without assuming one for the transaction. -/
theorem ParseReturned.rejected (run : ParseReturned out u w method signature key)
    (err : w.regs 3 ≠ 0) (digest : List UInt8) :
    Secp256k1.Ecdsa.verifyEncoded false key.data signature.data.dropLast digest = false := by
  apply verifyEncoded_of_failed_parse
  by_cases ok : keyParses key.data = true
  · right
    exact Bool.eq_false_iff.mpr (fun good => err (run.accepted.mpr ⟨ok, good⟩))
  exact Or.inl (Bool.eq_false_iff.mpr ok)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
