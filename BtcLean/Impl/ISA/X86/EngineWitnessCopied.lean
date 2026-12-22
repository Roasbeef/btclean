import BtcLean.Impl.ISA.X86.EngineWitnessCopiedCaller

/-!
  # Both x86-64 CHECKSIG object copies at the selected input

  Checked claims:
  * The same handler resumes, copies its verifier twice, reloads the
    original engine and signature length and tests the parse response.
  * The two setup points retain the live stack, frame and interface.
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

variable {method : UInt8} {b d q : State}

/-- The constructor return and the original two pop results are still
linked through each modeled scratch choice and both parser returns. -/
theorem Constructed.savedCallerWith (built : Constructed b d) (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (verifier : ∃ t, CheckSigPopped m sig signature key s t ∧
      BaseCall permissions checkFrame (window 0) t v)
    (parser : ParserPath v out)
    (call : CheckSigCall m sig h signature key z s) :
    readLE d.mem (resultSP + 1096) 8 = window 0 ∧
    readLE d.mem (resultSP + 352) 8 = word signature.data.length ∧
    readLE d.mem (resultSP + 1048) 8 = s.regs 5 ∧
    readLE d.mem (resultSP + 1056) 8 = btcdAMD64DispatchOpcodeBase + 2543 := by
  have hold := built.through back choice run
  have start := parser.2.2
  unfold Framed at hold start
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [hold, start]
  exact BaseVerifier.savedCallerWith verifier call

/-- The clear-flag call preserves its receiver, length, frame and link. -/
theorem Constructed.savedCaller (built : Constructed b d) (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (call : CheckSigCall m sig h signature key z s) :
    readLE d.mem (resultSP + 1096) 8 = window 0 ∧
    readLE d.mem (resultSP + 352) 8 = word signature.data.length ∧
    readLE d.mem (resultSP + 1048) 8 = s.regs 5 ∧
    readLE d.mem (resultSP + 1056) 8 = btcdAMD64DispatchOpcodeBase + 2543 :=
  built.savedCallerWith back choice run entry.context.call.path entry.path call

/-- The measured verification or error setup after the two full object copies. -/
structure Copied (signature : Script.Token) (d q : State) : Prop where
  /-- The same activation executes both loops and the linked interface test. -/
  trace : CheckedTrace permissions d q
  /-- The nil tag alone selects the verification setup. -/
  pc : q.pc = btcdAMD64OpcodeCheckSigBase + (if q.regs 7 = 0 then 2318 else 2214)
  /-- The upper temporary and active verifier are written in order. -/
  mem : q.mem = verifierMoves d.mem resultSP
  /-- The caller frame, thread and XMM15 remain live. -/
  stack : q.regs 4 = resultSP ∧ q.regs 5 = d.regs 5 ∧ q.regs 14 = 0x6000 ∧
    q.fsBase = d.fsBase ∧ q.regs 46 = 0 ∧ q.regs 47 = 0
  /-- The handler reloads its receiver and measured signature length. -/
  args : q.regs 9 = window 0 ∧ q.regs 3 = word signature.data.length
  /-- The handler keeps the original error words in DI and SI. -/
  error : q.regs 7 = d.regs 0 ∧ q.regs 6 = d.regs 3

/-- The two sites and the interface test execute on the constructor's
actual return, with both operands reloaded from their saved slots. -/
theorem Constructed.resumeWith (built : Constructed b d) (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (verifier : ∃ t, CheckSigPopped m sig signature key s t ∧
      BaseCall permissions checkFrame (window 0) t v)
    (parser : ParserPath v out) (loaded : CheckSigCode v.mem)
    (call : CheckSigCall m sig h signature key z s) :
    ∃ q, Copied signature d q := by
  obtain ⟨vm, len, _⟩ :=
    built.savedCallerWith back choice run verifier parser call
  have code := loaded.handler.after
    (parser.kept.trans (built.kept back choice run))
  obtain ⟨q, path, pc, heap, tls, stack, bp, g, low, high, engine, n, tag, data⟩ :=
    copiedResult (s := d) (p := permissions) (sp := resultSP) code.1 code.2.1 built.pc
      built.stack.1 (readable (by decide)) (writable (by decide) (by decide))
  exact ⟨q, path, by rw [tag, pc], heap, ⟨stack, bp, g.trans built.abi.1, tls,
    low.trans built.abi.2.2.1, high.trans built.abi.2.2.2⟩,
    ⟨engine.trans vm, n.trans len⟩, tag, data⟩

/-- The clear-flag entry reaches the checked copies and the interface test. -/
theorem Constructed.resume (built : Constructed b d) (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (call : CheckSigCall m sig h signature key z s) :
    ∃ q, Copied signature d q :=
  built.resumeWith back choice run entry.context.call.path entry.path
    entry.context.call.loaded call

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
