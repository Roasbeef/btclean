import BtcLean.Impl.ISA.RV64.EngineWitnessCopiedFields

/-!
  # Caller state at the RV64 verifier branch

  Checked claims:
  * The opcode retains the dispatch link and the original transaction.
  * Both input slices still hold the exact selected payloads.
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

variable {y b d : State}

/-- Only the two copy targets can change during the opcode's
reload and interface test. -/
theorem Copied.frame (copy : Copied signature d out) :
    Framed d.mem out.mem (checkSigSP + 432) 592 :=
  copy.mem.symm ▸ verifierMoves_framed d.mem

/-- The frame retains all non-stack bytes protected by the caller. -/
theorem Copied.kept (copy : Copied signature d out) :
    Core.Heap.Preserved live old 296 d.mem out.mem :=
  fun _ _ span gap => copy.frame _ _ (outside (by decide) (by decide) span gap)

/-- The dispatcher link, original receiver and signature length
remain available for the later verifier call and its return. -/
theorem Copied.linksWith {bits : Word} (copy : Copied signature d out) (built : Constructed b d)
    (back : VerifierRecord t w y b) (choice : VerifierSelected t w y)
    (run : ParseReturned t u w method signature key bits)
    (verifier : BaseVerifier sig signature key a s) (parser : ParserPath s t) :
    readLE out.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760 ∧
    readLE out.mem (checkSigSP + 1096) 8 = window 0 ∧
    readLE out.mem (checkSigSP + 360) 8 = word signature.data.length := by
  refine ⟨(copy.frame _ _ (separate (by decide) (by decide) (by decide))).trans
    (built.links back choice).2, ?_⟩
  obtain ⟨vm, len, _⟩ := built.savedCallerWith back choice run verifier parser
  rw [copy.mem, (verifierMoves_saved _).1, (verifierMoves_saved _).2]
  exact ⟨vm, len⟩

/-- The clear-flag entry retains the link, engine and signature length. -/
theorem Copied.links (copy : Copied signature d out) (built : Constructed b d)
    (back : VerifierRecord t w y b) (choice : VerifierSelected t w y)
    (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t) :
    readLE out.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760 ∧
    readLE out.mem (checkSigSP + 1096) 8 = window 0 ∧
    readLE out.mem (checkSigSP + 360) 8 = word signature.data.length :=
  copy.linksWith built back choice run entry.receiver.context.call entry.path

/-- The two stack copies retain the original engine and its script
array throughout either continuation. -/
theorem Copied.fixed (copy : Copied signature d out) (built : Constructed b d)
    (back : VerifierRecord t w y b) (choice : VerifierSelected t w y)
    (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t) :
    FromConstructor m i sig h out.mem :=
  (built.fixed back choice run entry).after (fun _ _ read => copy.frame _ _
    (read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))))

/-- The two argument ranges still contain the actual selected
key and signature bytes. -/
theorem Copied.slices (copy : Copied signature d out) (built : Constructed b d)
    (back : VerifierRecord t w y b) (choice : VerifierSelected t w y)
    (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t) :
    ParserSlice m out.mem (t.regs 10) (t.regs 11) key.data ∧
    ParserSlice m out.mem (t.regs 13) (t.regs 14) signature.data := by
  have slice {ptr len : Word} {bytes : List UInt8} (arg : ParserSlice m d.mem ptr len bytes) :
      ParserSlice m out.mem ptr len bytes :=
    ⟨arg.1, arg.2.1, fun _ hj => (copy.kept.byte arg.2.1.backing arg.2.1.outside hj).trans
      (arg.2.2.1 _ hj), arg.2.2.2⟩
  obtain ⟨pk, sig⟩ := built.slices back choice run entry
  exact ⟨slice pk, slice sig⟩

/-- The reloaded receiver still contains the transaction selected
at the constructor, including the two complete record tables. -/
theorem Copied.transaction (copy : Copied signature d out) (built : Constructed b d)
    (back : VerifierRecord t w y b) (choice : VerifierSelected t w y)
    (run : ParseReturned t u w method signature key)
    (entry : ParserEntry (verifierMemory body i input sig h) body i sig h signature key a s t)
    (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    TxFixture.BodyAt out.mem (out.regs 16 + 8) i body := by
  have hold := transactionKept (entry.kept.trans ((built.kept back choice run).trans copy.kept))
  have tx := TxFixture.bodyAt bounds selected script (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits hold
  rw [copy.args.1]
  exact (copy.fixed built back choice run entry).moved tx hold

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
