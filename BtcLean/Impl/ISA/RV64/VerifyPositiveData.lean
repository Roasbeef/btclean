import BtcLean.Impl.ISA.RV64.VerifyPositiveFrame

/-!
  # Live verifier inputs across the two RV64 allocations

  After the second interpreter returns, the verifier reloads the script
  header and canary and may read the witness vector. The allocation
  responses must preserve each of those live ranges.

  Checked claims:
  * Live reads outside all three frames and the optional error output
    see their original values.
  * The two responses leave all three executable ranges loaded.
  * The same template preconditions hold after the numeric push.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Success Both)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {s t : State}
  {base sp low tmp guard witness err buf fresh code a : Word} {enabled empty : Bool}
  {live : Word → Prop} {response : State → Option State} {n k : Nat}

/-- A protected input is live and outside the verifier, interpreter
and allocation helper frames and optional status word. -/
def Protected (live : Word → Prop) (sp low err a : Word) (n : Nat) : Prop :=
  Span live a n ∧ DisjointRead low 144 a n ∧ Outside sp err a n

/-- Each field of a protected input is itself protected. -/
theorem Protected.field (safe : Protected live sp low err a n)
    (off size : Nat) (fits : off + size ≤ n) :
    Protected live sp low err (a + BitVec.ofNat 64 off) size :=
  ⟨safe.1.field _ _ fits, safe.2.1.field _ _ fits, safe.2.2.field _ _ fits⟩

/-- Every protected read sees its original value after the successful
second interpreter invocation. -/
theorem positiveRead (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (done : Success p live s.regs s.mem low (child sp) n buf fresh t)
    (safe : Protected live sp low (r 15) a k) : readLE t.mem a k = readLE s.mem a k := by
  obtain ⟨_, _, dst, _, _, _, _, data, status, _⟩ := call
  obtain ⟨_, _, _, _, _, _, _, effects⟩ := done
  have fields : Fields sp (r 15) s.regs := ⟨.inr data, status⟩
  apply Eq.trans _ (Eval.result_read _ (fields.outside safe.2.2))
  apply effects _ _ safe.1 safe.2.1 safe.2.2.2.1
  rw [dst]
  exact safe.2.2.1.storeField 56 24 (by decide)

/-- The original witness cursors still encode the same emptiness bit. -/
theorem WitnessView.positive (view : WitnessView p s.mem witness empty)
    (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (done : Success p live s.regs s.mem low (child sp) n buf fresh t)
    (safe : Protected live sp low (r 15) witness 16) :
    WitnessView p t.mem witness empty := by
  have first : Protected live sp low (r 15) witness 8 := by
    simpa using safe.field 0 8 (by decide)
  refine ⟨view.1, view.2.1, ?_⟩
  erw [positiveRead call done first, positiveRead call done (safe.field 8 8 (by decide))]
  exact view.2.2

/-- All symbols and external data needed by the template checks stay
live while the interpreter allocates the payload and stack vector. -/
structure Reserved (live : Word → Prop) (base sp low witness : Word)
    (r : Nat → Word) (enabled : Bool) : Prop where
  /-- The calling verifier can resume. -/
  verifier : Span live base verdictCode.size
  /-- The linked P2SH predicate remains available. -/
  p2sh : Span live (base + 0x5504) coreRV64IsPayToScriptHash.size
  /-- The linked witness predicate remains available. -/
  program : Span live (base + 0x5ab2) coreRV64IsWitnessProgram.size
  /-- The guard pointer survives both allocation calls. -/
  cell : Protected live sp low (r 15) (base + 0x6b6b06) 8
  /-- The prevector raw size survives both allocation calls. -/
  length : Protected live sp low (r 15) (r 11 + 28) 4
  /-- With witness enforcement, the two cursor words are protected. -/
  cursors : enabled → Protected live sp low (r 15) witness 16

/-- A template symbol survives the interpreter's two allocation calls. -/
theorem TemplateText.positive {image : Array (BitVec 8)}
    (text : TemplateText p s.mem tmp a image)
    (run : Both p live response code low buf fresh s t) (span : Span live a image.size) :
    TemplateText p t.mem tmp a image :=
  ⟨run.mapped text.1 text.2.1 span, text.2⟩

/-- The second interpreter return establishes the same guard pointer,
template inputs, witness view and code mappings as at its entry. -/
theorem TemplateEnv.afterEval
    (env : TemplateEnv p s.mem base sp tmp guard witness r enabled empty
      (Protected live sp low (r 15)))
    (mapped : ∀ {a : Word} {image : Array (BitVec 8)}, Text.Mapped a image s.mem →
      TextAccess p a image.size → Span live a image.size → Text.Mapped a image t.mem)
    (read : ∀ {a : Word} {n : Nat}, Protected live sp low (r 15) a n →
      readLE t.mem a n = readLE s.mem a n)
    (keep : Reserved live base sp low witness r enabled) :
    TemplateEnv p t.mem base sp tmp guard witness r enabled empty := by
  have text {a : Word} {image : Array (BitVec 8)} (before : TemplateText p s.mem tmp a image)
      (span : Span live a image.size) : TemplateText p t.mem tmp a image :=
    ⟨mapped before.1 before.2.1 span, before.2⟩
  refine ⟨text env.code keep.verifier, text env.p2sh keep.p2sh,
    text env.program keep.program, env.top, env.aligned, env.frame, env.localStack,
    ⟨env.cell.1, env.cell.2.1, (read keep.cell).trans env.cell.2.2⟩,
    env.key, ⟨env.length.1, env.length.2.1, ?_⟩, ?_⟩
  · exact env.length.2.2.after (read keep.length)
      (fun _ _ h => ⟨h.1, h.2.1, trivial⟩)
      (fun _ _ h i k fit => read (h.2.2.field i k fit))
  · intro on
    obtain ⟨away, view⟩ := env.vector on
    have safe := keep.cursors on
    have first : Protected live sp low (r 15) witness 8 := by
      simpa using safe.field 0 8 (by decide)
    refine ⟨away, view.1, view.2.1, ?_⟩
    erw [read first, read (safe.field 8 8 (by decide))]
    exact view.2.2

/-- The second interpreter return establishes the same guard pointer,
template inputs, witness view and code mappings as at its entry. -/
theorem TemplateEnv.positive
    (env : TemplateEnv p s.mem base sp tmp guard witness r enabled empty
      (Protected live sp low (r 15)))
    (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (done : Success p live s.regs s.mem low (child sp) n buf fresh t)
    (run : Both p live response code low buf fresh s t)
    (keep : Reserved live base sp low witness r enabled) :
    TemplateEnv p t.mem base sp tmp guard witness r enabled empty := by
  exact env.afterEval (s := s) (t := t) (fun image ex span => run.mapped image ex span)
    (fun safe => positiveRead call done safe) keep

end BtcLean.Impl.ISA.RV64.Verify
