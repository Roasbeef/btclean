import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierConstructed
import BtcLean.Impl.ISA.RV64.ExecuteVerifierResume

/-!
  # Recovering the RV64 CHECKSIG caller across the constructor

  Checked claims:
  * The saved receiver and signature length come from the original two pops.
  * Both exits retain the goroutine and the complete handler image.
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

/-- The original CHECKSIG pop saved the engine and signature length
at the words read after both verifier copies. -/
theorem BaseVerifier.savedCaller (start : BaseVerifier sig signature key a s) :
    readLE s.mem (checkSigSP + 1096) 8 = window 0 ∧
    readLE s.mem (checkSigSP + 360) 8 = word signature.data.length := by
  obtain ⟨z, _, _, pops, ready, init, _, mem⟩ := start.path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, saved⟩ := ready
  obtain ⟨_, _, _, _, _, len, _⟩ := pops.result
  rw [mem, init.2.2.2 _ _ (separate (by decide) (by decide) (by decide)),
    init.2.2.2 _ _ (separate (by decide) (by decide) (by decide)), saved]
  exact ⟨(signatureSaved_framed z.mem checkSigSP _ _ _ _ _
    (separate (by decide) (by decide) (by decide))).trans pops.saved.2.2.2.1,
    (Scan.read_eight ..).trans len⟩

/-- Both parser replies, the constructor and the intervening copies
leave the engine spill and signature length available. -/
theorem Constructed.savedCallerWith {bits : Word} (built : Constructed b d)
    (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key bits)
    (verifier : BaseVerifier sig signature key a s) (parser : ParserPath s t) :
    readLE d.mem (checkSigSP + 1096) 8 = window 0 ∧
    readLE d.mem (checkSigSP + 360) 8 = word signature.data.length ∧
    d.regs 27 = 0x6000 := by
  have keep := built.throughWith back choice run
  have start := verifier.savedCaller
  refine ⟨?_, ?_, ?_⟩
  · exact (keep _ _ (separate (by decide) (by decide) (by decide))).trans
      ((parser.frame _ _ (separate (by decide) (by decide) (by decide))).trans start.1)
  · exact (keep _ _ (separate (by decide) (by decide) (by decide))).trans
      ((parser.frame _ _ (separate (by decide) (by decide) (by decide))).trans start.2)
  rw [built.2.2.2.2.1, back.2.2.2.1, choice.arm.2.1, run.regs.2.2.1, run.start.1.thread]

/-- The original clear-flag entry supplies both saved caller words. -/
theorem Constructed.savedCaller (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t) :
    readLE d.mem (checkSigSP + 1096) 8 = window 0 ∧
    readLE d.mem (checkSigSP + 360) 8 = word signature.data.length ∧
    d.regs 27 = 0x6000 :=
  built.savedCallerWith back choice run entry.receiver.context.call entry.path

/-- The constructor returns to the same linked handler that supplied
its inputs, through all intervening parser and service frames. -/
theorem Constructed.handlerWith {bits : Word} (built : Constructed b d)
    (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key bits)
    (verifier : BaseVerifier sig signature key a s) (parser : ParserPath s t)
    (code : CheckSigCode a.mem) :
    Loaded live old d.mem btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig
      (TextAccess permissions btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size) := by
  apply code.handler.after
  refine Core.Heap.Preserved.trans ?_ (parser.kept.trans (built.keptWith back choice run))
  intro x n held gap
  exact verifier.read (outside (by decide) (by decide) held gap)
    (((equalWindow 0 (by decide) 440 (by decide)).apart held).storeField 296 8 (by decide))

/-- The clear-flag call retains the same linked handler. -/
theorem Constructed.handler (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t)
    (code : CheckSigCode a.mem) :
    Loaded live old d.mem btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig
      (TextAccess permissions btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size) :=
  built.handlerWith back choice run entry.receiver.context.call entry.path code

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
