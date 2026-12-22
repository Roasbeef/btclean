import BtcLean.Impl.ISA.RV64.ExecuteLegacyCall
import BtcLean.Impl.ISA.RV64.EngineWitnessLegacyCall

/-!
  # The RV64 base verifier call and both outer links

  The verified tag lives in the same caller frame as the receiver.
  The method reserves 24 bytes and writes its link in the first word.

  Checked claims:
  * The actual receiver and guard reach the base verifier entry.
  * The new frame retains both outer links, the guard and all code.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x : State}

/-- The signature method allocates 24 bytes below the handler. -/
def methodSP : Word := checkSigSP - 24

/-- The legacy method is called through the actual tag and incoming
receiver, retaining the original handler and dispatcher links. -/
structure LegacyMethod (r x : State) : Prop where
  /-- All intervening instructions use the linked code. -/
  trace : CheckedTrace permissions r x
  /-- The target is the actual base verifier. -/
  pc : x.pc = btcdRV64BaseSigVerifierVerifyBase
  /-- The method will return to the linked signature wrapper. -/
  link : x.regs 1 = btcdRV64SigVerifierVerifyBase + 68
  /-- The stack includes the new 24-byte frame. -/
  stack : x.regs 2 = methodSP
  /-- The same goroutine remains active. -/
  thread : x.regs 27 = 0x6000
  /-- The first argument points into the original verifier. -/
  receiver : x.regs 10 = r.regs 10 + 8
  /-- Both stores saved the opcode link in a single word. -/
  mem : x.mem = storeLE 8 r.mem (methodSP + 0#64) (btcdRV64OpcodeCheckSigBase + 2048)
  /-- The split-stack bound still comes from the selected goroutine. -/
  guard : readLE x.mem (0x6000 + 16) 8 = 0x7000
  /-- The wrapper's saved link points to the original opcode. -/
  handler : readLE x.mem methodSP 8 = btcdRV64OpcodeCheckSigBase + 2048
  /-- The opcode will still return to the original dispatcher. -/
  dispatch : readLE x.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760
  /-- All bytes of the linked method are present and executable. -/
  code : Loaded live old x.mem btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify
    (TextAccess permissions btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify.size)

/-- A single aligned word encloses all writes by the signature wrapper. -/
theorem LegacyMethod.frame (call : LegacyMethod r x) : Framed r.mem x.mem methodSP 8 := by
  rw [call.mem, BitVec.add_zero]
  exact fun _ _ gap => gap.read_store _ _

/-- All live data outside the constructor frame survives the wrapper. -/
theorem LegacyMethod.kept (call : LegacyMethod r x) :
    Preserved live old 296 r.mem x.mem :=
  fun _ _ held safe => call.frame _ _ (outside (by decide) (by decide) held safe)

/-- The linked wrapper saves the handler return and calls the base
verifier on the embedded object when the actual tag is one. -/
theorem Routed.baseWith {bits : Word} (route : Routed z r)
    (copy : Copied signature d z)
    (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key bits)
    (original : readLE t.mem (0x6000 + 16) 8 = 0x7000)
    (loaded : Loaded live old t.mem btcdRV64BaseSigVerifierVerifyBase
      btcdRV64BaseSigVerifierVerify
      (TextAccess permissions btcdRV64BaseSigVerifierVerifyBase
        btcdRV64BaseSigVerifierVerify.size))
    (saved : readLE z.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760)
    (ok : z.regs 13 = 0) : ∃ x, LegacyMethod r x := by
  obtain ⟨⟨pc, ra, sp, g, obj, mem⟩, tag, _⟩ := route.receiverWith copy built back run ok
  have kept := ((built.keptWith back choice run).trans copy.kept).trans route.kept
  have guard := (kept _ _ (low (by decide)) (separate (by decide) (by decide) (by decide))).trans
    original
  have code := route.code.verify
  have safe : DisjointRead (methodSP + 0#64) 8
      btcdRV64SigVerifierVerifyBase btcdRV64SigVerifierVerify.size :=
    separate (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨x, trace, start, link, top, thread, ptr, stored⟩ :=
    callLegacyMethod (sp := methodSP) (r := r.regs) code.1 code.2.1
      (by rw [g]; exact ⟨by decide, readable (by decide)⟩) (by rw [g, sp, guard]; decide)
      (by rw [sp]; decide) ⟨by decide, writable (by decide) (by decide)⟩ safe
      (by rw [obj]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [obj]; exact separate (by decide) (by decide) (by decide)) tag
  rw [← pc] at trace
  rw [ra] at stored
  have frame : Framed r.mem x.mem methodSP 8 := by
    rw [stored, BitVec.add_zero]
    exact fun _ _ gap => gap.read_store _ _
  have hold : Preserved live old 296 r.mem x.mem :=
    fun _ _ held gap => frame _ _ (outside (by decide) (by decide) held gap)
  refine ⟨x, trace, start, link, top, thread.trans g, ptr, stored, ?_, ?_, ?_,
    loaded.after (kept.trans hold)⟩
  · exact (frame _ _ (separate (by decide) (by decide) (by decide))).trans guard
  · rw [stored, BitVec.add_zero, Scan.read_eight]
  rw [frame _ _ (separate (by decide) (by decide) (by decide)), mem]
  exact saved

/-- The clear-flag parser supplies the same method image and dispatcher link. -/
theorem Routed.base (route : Routed z r) (copy : Copied signature d z)
    (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t)
    (ok : z.regs 13 = 0) : ∃ x, LegacyMethod r x :=
  route.baseWith copy built back choice run entry.guard (entry.code 8 rfl)
    (copy.links built back choice run entry).1 ok

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
