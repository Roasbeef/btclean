import BtcLean.Impl.ISA.X86.VerifyItemEncodingAlternate
import BtcLean.Impl.ISA.X86.VerifyNullSignaturePassed

/-!
  # The signature encoding test on either form of signature

  Core accepts an empty signature before it consults DERSIG. A nonempty
  signature reaches the same return when its encoding passes.

  Checked claims:
  * Equal slot bounds select the success block for every flag word.
  * Both accepted cases give one record of the checked helper return.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Secp256k1
open Eval.Consensus (argument)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v w first entry middle signed result : State}
  {flags : Script.Flags} {signature key : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

/-- The measured bounds agree, so the checked signature routine takes
the success branch with either setting of DERSIG. -/
theorem ItemEncodingInput.emptyGate
    (h : ItemEncodingInput flags [] key array ptr address s) :
    ∃ entry t, EncodingInvocation flags coreAMD64CheckSignatureEncodingBase
        (coreAMD64EvalCheckSigBase + 662) array s entry ∧ entry.regs 2 = registers 9 ∧
      CheckedTrace permissions entry t ∧ t.pc = coreAMD64CheckSignatureEncodingBase + 106 ∧
      t.mem = signatureSaves s entry ∧ t.regs 4 = findSP + 96 ∧ t.fsBase = 0x6000 := by
  obtain ⟨entry, call, status⟩ := h.invoke
  have ex := executable (a := coreAMD64CheckSignatureEncodingBase)
    (n := coreAMD64CheckSignatureEncoding.size) (by decide) (by decide +kernel)
  obtain ⟨_, z, saved, pc, tls, mem, top, arg, mask, err⟩ :=
    Eval.Encoding.signatureSaveStatus (sp := findSP) (fs := entry.fsBase) (f := entry.flags)
      (Eval.preserve call.trace h.helper ex) ex call.frame.1
      (writable (by decide) (by decide))
  rw [VectorFrame.addZero, ← call.entry] at saved
  have trace : CheckedTrace permissions entry z := saved
  have seg := tls.trans call.frame.2.1
  have reads : Scan.Framed s.mem z.mem findSP 192 := mem.symm ▸ call.saves
  have gap : DisjointRead findSP 192 array 96 := h.stack.apart (held (by decide))
  obtain rfl := h.stack.storage.2.1.null ptr (by simp)
  have slot : Core.Output.Holds s.mem array 0 0 [] := by
    simpa [word] using h.stack.storage.1 0 (by simp)
  have same : readLE z.mem array 8 = readLE z.mem (array + 8) 8 := by
    rw [reads array 8 (by simpa using gap.field 0 8 (by decide)),
      reads (array + 8) 8 (gap.field 8 8 (by decide)), slot.1.1, slot.1.2.1]
    decide
  have access : UserSpan permissions.readable array 96 := h.stack.storage.2.2.1.2.1
  obtain ⟨_, t, path, next, fs, updated, rsp⟩ :=
    Eval.Consensus.emptySignatureFlags (f := z.flags) (fs := z.fsBase)
      (Eval.preserve (call.trace.trans trace) h.helper ex) ex top
      (arg.trans call.args.1) (by simpa using access.field 0 16 (by decide)) same
      (by rw [seg]; exact readable (by decide)) (writable (by decide) (by decide))
  rw [← pc] at path
  refine ⟨entry, t, call, status, trace.trans path, next, ?_, rsp, fs.trans seg⟩
  rw [updated, seg, reads _ _ (separate (by decide) (by decide) (by decide)), mem,
    signatureSaves]
/-- Both settings of DERSIG give the same successful return for
the original null slot. The actual status address survives the call. -/
theorem ItemEncodingInput.emptyPassed
    (h : ItemEncodingInput flags [] key array ptr address first) :
    ∃ signed, NullSignaturePassed flags array first signed := by
  obtain ⟨sigEntry, middle, call, status, steps, pc, mem, top, fs⟩ := h.emptyGate
  have code := Eval.preserve call.trace h.helper
    (executable (by decide) (by decide +kernel))
  have reads : Scan.Framed first.mem middle.mem findSP 192 := by
    rw [mem, signatureSaves]
    exact Scan.Framed.write (by decide) call.saves
  have link : readLE middle.mem (findSP + 184) 8 = coreAMD64EvalCheckSigBase + 662 := by
    simp (disch := first | apply separate <;> decide | fail) only
      [mem, signatureSaves, Eval.CheckSig.prologue, DisjointRead.read_store]
    rw [call.mem]
    exact Scan.read_eight _ _ _
  have canary : readLE middle.mem (findSP + 120#64) 8 = readLE middle.mem
      (middle.fsBase + 40) 8 := by
    rw [fs, reads (0x6000 + 40) 8 (separate (by decide) (by decide) (by decide)), mem,
      signatureSaves]
    exact Scan.read_eight _ _ _
  have ex : UserSpan permissions.executable coreAMD64CheckSignatureEncodingBase
      coreAMD64CheckSignatureEncoding.size := executable (by decide) (by decide +kernel)
  obtain ⟨before, signed, path, decoded, ret, target, same, seg, rsp, ax, bx, bp,
    a, b, c, d, _⟩ := Eval.Encoding.signatureReturn (f := middle.flags)
      (Eval.preserve steps code ex) ex top
      (readable (by decide)) (by rw [fs]; exact readable (by decide)) canary
      (by rw [link]; decide)
  rw [← pc] at path
  have trace : CheckedTrace permissions middle signed := path.tail ret
  refine ⟨signed, ⟨sigEntry, call, status, before, signed, steps.trans path, decoded, ret, rfl⟩,
    call.trace.trans (steps.trans trace), target.trans link, ax,
    ⟨rsp, seg.trans fs, trace.direction.trans (steps.direction.trans call.frame.2.2)⟩,
    by rw [same]; exact reads, ?_⟩
  simp (disch := first | apply separate <;> decide | fail) only
    [mem, signatureSaves, Eval.CheckSig.prologue, DisjointRead.read_store, Scan.read_eight]
    at bx bp a b c d
  intro j hj
  refine Eq.trans ?_ (call.saved j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption


/-- An accepted nonempty signature gives the same return record, so
the key check needs only one caller statement. -/
theorem EncodingReturned.passed
    (run : EncodingReturned flags signature ptr array s t)
    (yes : encodingAccepted flags signature = true) : NullSignaturePassed flags array s t := by
  obtain ⟨entry, u, v, g, path, before, last, steps, decoded, ret, same⟩ := run.path
  exact ⟨⟨entry, g.call, g.status, before, last,
      (g.trace.trans path.trace).trans steps, decoded, ret, same⟩, run.trace, run.pc,
    by rw [run.value, yes]; rfl, run.frame, fun a n gap => run.reads a n gap (by simp [yes]),
    run.kept⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
