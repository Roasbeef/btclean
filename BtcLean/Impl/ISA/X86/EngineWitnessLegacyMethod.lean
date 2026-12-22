import BtcLean.Impl.ISA.X86.EngineWitnessLegacyCall
import BtcLean.Impl.ISA.X86.ExecuteLegacyCall

/-!
  # Calling the x86-64 base verifier

  Checked claims:
  * The real wrapper reads the legacy tag and calls the base method.
  * Its saved BP, new link and both outer links survive at entry.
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

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x : State}

/-- The wrapper's BP, two local words and pushed return use 32 bytes. -/
def methodSP : Word := issueSP - 32

/-- The checked wrapper reaches the legacy base method, with the
caller links and the original receiver location still available. -/
structure LegacyMethod (r x : State) : Prop where
  /-- The linked wrapper reached the call. -/
  trace : CheckedTrace permissions r x
  /-- The next PC is the entry of the base method. -/
  pc : x.pc = btcdAMD64BaseSigVerifierVerifyBase
  /-- RAX selects the embedded receiver. -/
  receiver : x.regs 0 = r.regs 0 + 8
  /-- The wrapper installed a frame on the same Go stack. -/
  stack : x.regs 4 = methodSP ∧ x.regs 5 = methodSP + 24 ∧ x.regs 14 = 0x6000 ∧
    x.fsBase = r.fsBase ∧ x.regs 46 = 0 ∧ x.regs 47 = 0
  /-- Only the link and BP were stored. -/
  mem : x.mem = legacyWrites r.mem methodSP (r.regs 5)
  /-- The goroutine retains its actual guard. -/
  guard : readLE x.mem (0x6000 + 16) 8 = 0x7000
  /-- The method's RET will use the wrapper's +61 link. -/
  link : readLE x.mem methodSP 8 = btcdAMD64SigVerifierVerifyBase + 61
  /-- The wrapper saved CHECKSIG's BP. -/
  saved : readLE x.mem (methodSP + 24) 8 = r.regs 5
  /-- The wrapper returns to the same CHECKSIG caller. -/
  handler : readLE x.mem issueSP 8 = btcdAMD64OpcodeCheckSigBase + 2331
  /-- CHECKSIG retains its own return to the dispatcher. -/
  dispatch : readLE x.mem (resultSP + 1056) 8 = btcdAMD64DispatchOpcodeBase + 2543
  /-- The base method's actual image is loaded and executable. -/
  code : Loaded live old x.mem btcdAMD64BaseSigVerifierVerifyBase
    btcdAMD64BaseSigVerifierVerify (UserSpan permissions.executable
      btcdAMD64BaseSigVerifierVerifyBase btcdAMD64BaseSigVerifierVerify.size)

private theorem legacyFrame (mem : x.mem = legacyWrites r.mem methodSP (r.regs 5)) :
    Framed r.mem x.mem methodSP 32 := by
  intro a n gap
  have start : DisjointRead methodSP 8 a n := gap.storeField 0 8 (by decide)
  erw [mem, legacyWrites, start.read_store, (gap.storeField 24 8 (by decide)).read_store]

/-- All reads disjoint from the 32-byte frame agree with the caller. -/
theorem LegacyMethod.frame (call : LegacyMethod r x) : Framed r.mem x.mem methodSP 32 :=
  legacyFrame call.mem

/-- The protected caller ranges survive both stores. -/
theorem LegacyMethod.kept (call : LegacyMethod r x) :
    Core.Heap.Preserved live old 296 r.mem x.mem :=
  fun _ _ held gap => call.frame _ _ (outside (by decide) (by decide) held gap)

/-- The checked nil result and tag-one receiver lead to the actual
base method, preserving the goroutine guard and outer caller links. -/
theorem Routed.baseWith (route : Routed q r) (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (original : readLE out.mem (0x6000 + 16) 8 = 0x7000)
    (loaded : Loaded live old out.mem btcdAMD64BaseSigVerifierVerifyBase
      btcdAMD64BaseSigVerifierVerify
      (UserSpan permissions.executable btcdAMD64BaseSigVerifierVerifyBase
        btcdAMD64BaseSigVerifierVerify.size))
    (saved : readLE q.mem (resultSP + 1056) 8 = btcdAMD64DispatchOpcodeBase + 2543)
    (ok : q.regs 7 = 0) : ∃ x, LegacyMethod r x := by
  obtain ⟨⟨pc, ptr, _⟩, link, tag, _⟩ := route.receiver copy built back choice run ok
  have kept := ((built.kept back choice run).trans copy.kept).trans route.kept
  have guard := (kept _ _ (low (by decide)) (separate (by decide) (by decide)
    (by decide))).trans original
  obtain ⟨top, _, g, _, lo, hi⟩ := route.stack
  have code := route.code.verify
  obtain ⟨_, x, path, next, arg, sp, bp, thread, fs, zero, upper, mem⟩ :=
    callLegacyMethod (sp := methodSP) (r := r.regs) (f := r.flags) (fs := r.fsBase)
      code.1 code.2.1 (writable (by decide) (by decide))
      (by rw [g]; exact readable (by decide)) (by rw [g, guard]; decide) top
      (by rw [ptr]; exact readable (by decide))
      (by rw [ptr]; exact separate (by decide) (by decide) (by decide)) tag
  rw [← pc] at path
  have frame := legacyFrame (x := x) (r := r) mem
  have hold : Core.Heap.Preserved live old 296 r.mem x.mem :=
    fun _ _ held gap => frame _ _ (outside (by decide) (by decide) held gap)
  refine ⟨x, path, next, arg, ⟨sp, bp, thread.trans g, fs, zero.trans lo, upper.trans hi⟩,
    mem, ?_, ?_, ?_, ?_, ?_, loaded.after (kept.trans hold)⟩
  · exact (frame _ _ (separate (by decide) (by decide) (by decide))).trans guard
  · rw [mem, legacyWrites, readLE_store64]
  · have sep : DisjointRead methodSP 8 (methodSP + 24) 8 :=
      separate (by decide) (by decide) (by decide)
    rw [mem, legacyWrites, sep.read_store, readLE_store64]
  · exact (frame _ _ (separate (by decide) (by decide) (by decide))).trans link
  rw [frame _ _ (separate (by decide) (by decide) (by decide)),
    route.frame _ _ (separate (by decide) (by decide) (by decide))]
  exact saved

/-- The clear-flag parser supplies the same method image and dispatcher link. -/
theorem Routed.base (route : Routed q r) (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (caller : CheckSigCall m sig h signature key z s)
    (ok : q.regs 7 = 0) : ∃ x, LegacyMethod r x :=
  route.baseWith copy built back choice run entry.guard (entry.code 5 rfl)
    (copy.links built back choice run entry caller).2.2.2 ok

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
