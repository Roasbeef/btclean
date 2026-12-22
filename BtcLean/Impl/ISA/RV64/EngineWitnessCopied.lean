import BtcLean.Impl.ISA.RV64.EngineWitnessCopiedMemory

/-!
  # Reentering the RV64 CHECKSIG handler with the constructor result

  Checked claims:
  * Both copies use the actual caller stack and returned error words.
  * The handler selects its next branch from that interface.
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

/-- Both result copies and the actual error test return control to
the appropriate continuation in the linked CHECKSIG handler. -/
structure Copied (signature : Script.Token) (d out : State) : Prop where
  /-- Both linked loops execute from the previous return. -/
  trace : CheckedTrace permissions d out
  /-- Nil selects the verifier, while a parse error selects error handling. -/
  pc : out.pc = btcdRV64OpcodeCheckSigBase + (if out.regs 13 = 0 then 2032 else 1978)
  /-- The output memory contains the sequential copies. -/
  mem : out.mem = verifierMoves d.mem
  /-- The original stack pointer and goroutine remain active. -/
  stack : out.regs 2 = checkSigSP ∧ out.regs 27 = 0x6000
  /-- The caller reloads its original engine and signature length. -/
  args : out.regs 16 = window 0 ∧ out.regs 11 = word signature.data.length
  /-- The two words are the actual interface returned by the constructor. -/
  error : out.regs 13 = d.regs 10 ∧ out.regs 14 = d.regs 11

/-- The saved engine and length remain outside both stack writes. -/
theorem verifierMoves_saved (m : Memory) :
    readLE (verifierMoves m) (checkSigSP + 1096) 8 = readLE m (checkSigSP + 1096) 8 ∧
    readLE (verifierMoves m) (checkSigSP + 360) 8 = readLE m (checkSigSP + 360) 8 :=
  ⟨verifierMoves_framed m _ _ (separate (by decide) (by decide) (by decide)),
    verifierMoves_framed m _ _ (separate (by decide) (by decide) (by decide))⟩

/-- Both returned objects take the measured copies. The reloaded
signature length comes from the first CHECKSIG activation. -/
theorem Constructed.resumeWith {bits : Word} (built : Constructed b d)
    (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key bits)
    (verifier : BaseVerifier sig signature key a s) (parser : ParserPath s t)
    (code : CheckSigCode a.mem) :
    ∃ out, Copied signature d out := by
  obtain ⟨vm, n, g⟩ :=
    built.savedCallerWith back choice run verifier parser
  obtain ⟨image, ex, span, gap⟩ :=
    built.handlerWith back choice run verifier parser code
  have safe : DisjointRead checkSigSP 1104 btcdRV64OpcodeCheckSigBase
      btcdRV64OpcodeCheckSig.size := outside (by decide) (by decide) span gap
  have read : Span permissions.readable checkSigSP 1104 := readable (by decide)
  have write : Span permissions.writable checkSigSP 1104 := writable (by decide) (by decide)
  have top : d.regs 2 = checkSigSP := built.2.2.2.1
  obtain ⟨z, first, pc, mem, regs⟩ :=
    moveVerifier false image ex safe read write (by decide) built.2.1 top
  obtain ⟨v, last, next, heap, rest⟩ :=
    moveVerifier true (first.mapped image ex.2) ex safe read write (by decide)
      pc (regs.1.trans top)
  have path : CheckedTrace permissions d v := first.trans last
  change v.pc = btcdRV64OpcodeCheckSigBase + 1964 at next
  have saved := regs.trans rest
  obtain ⟨out, test, branch, same, stack, thread, engine, len, err, data⟩ :=
    inspectInterface (path.mapped image ex.2) ex read (by decide) (saved.1.trans top)
  rw [← next] at test
  rw [mem] at heap
  change v.mem = verifierMoves d.mem at heap
  rw [heap, (verifierMoves_saved _).1, vm] at engine
  rw [heap, (verifierMoves_saved _).2, n] at len
  exact ⟨out, path.trans test, by rw [err, branch], same.trans heap,
    ⟨stack, thread.trans (saved.2.1.trans g)⟩, ⟨engine, len⟩,
    err.trans saved.2.2.2.1, data.trans saved.2.2.2.2.1⟩

/-- The clear-flag entry reaches both object copies and the interface branch. -/
theorem Constructed.resume (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t)
    (code : CheckSigCode a.mem) :
    ∃ out, Copied signature d out :=
  built.resumeWith back choice run entry.receiver.context.call entry.path code

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
